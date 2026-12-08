# Pythagoras' Theorem in Lean 4, Explained for Humans

This repository contains a complete, machine-checked proof of the
Pythagorean theorem in the Lean 4 proof assistant, plus a plain-English
explanation of the proof and of how Lean works.

* The proof: [`Pythagoras.lean`](Pythagoras.lean)
* Lean version: 4.36.0
* Mathlib version: v4.36.0
* Check it yourself: run `lake exe cache get` once (this downloads the
  precompiled Mathlib library), then `lake build`. Or check just the file
  with `lake env lean Pythagoras.lean`. The proof compiles with no
  errors, uses no `sorry`, and `#print axioms` at the end of the file
  confirms it rests only on Lean's three standard axioms.

## 1. The theorem

Take a triangle with a right angle. Call the two sides that meet at the
right angle the legs, with lengths `a` and `b`, and call the side across
from the right angle the hypotenuse, with length `c`. Pythagoras'
theorem says:

```
a^2 + b^2 = c^2
```

The classic example is the 3-4-5 triangle: `3^2 + 4^2 = 9 + 16 = 25 = 5^2`.

The Lean file proves this in a more general and very useful language:
the language of vectors. A vector is an arrow with a length and a
direction. Two vectors are perpendicular when the angle between them is
90 degrees. If you place two perpendicular vectors tail to tail, their
sum is an arrow that plays the role of the hypotenuse, and the theorem
becomes:

> If vectors `x` and `y` are perpendicular, then
> `||x + y||^2 = ||x||^2 + ||y||^2`,
> where `||v||` means the length of the vector `v`.

This vector version is stated for any real inner product space, which
includes the ordinary plane, ordinary 3D space, and spaces with any
number of dimensions. The file then converts it back into the schoolbook
statement about distances between three points, first for points of any
inner product space (`pythagoras_dist`) and then specifically for points
of the Euclidean plane (`pythagoras_euclidean_plane`).

One piece of vocabulary matters for everything that follows. The inner
product of two vectors, written `⟪x, y⟫` in Lean, is a number computed
from the two vectors with two key properties:

* `⟪x, x⟫` is the squared length of `x`. In symbols, `⟪x, x⟫ = ||x||^2`.
* `⟪x, y⟫ = 0` exactly when `x` and `y` are perpendicular.

So "perpendicular" and "squared length", the two geometric ingredients
of the theorem, are both expressed through this one operation. That is
what makes the proof short: it is really one expansion plus the
observation that the perpendicularity hypothesis makes the middle of
the expansion disappear.

## 2. Walkthrough of the proof, step by step

Here is the main proof, `pythagoras`, with each Lean step matched to the
idea behind it. The full code is in `Pythagoras.lean`; the snippets
below are the heart of it.

The statement:

```lean
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

Read it as: for any real inner product space `E` and any two vectors
`x y : E`, if `⟪x, y⟫_ℝ = 0` (the hypothesis named `h`, saying `x` and
`y` are perpendicular), then `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`.

**Step 0: squared lengths are inner products.**
The proof first records the fact `‖z‖ ^ 2 = ⟪z, z⟫_ℝ` for any vector
`z`, under the local name `norm_sq`. In Mathlib this fact is called
`real_inner_self_eq_norm_sq`. Everything in the proof is computed with
inner products, then converted back to lengths at the end.

**Step 1: expand.**
The key computation expands `⟪x + y, x + y⟫` into four terms:

```lean
have expand : ⟪x + y, x + y⟫_ℝ
    = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  ring
```

This is the same move as the school algebra expansion
`(a + b)(a + b) = a*a + a*b + b*a + b*b`. The inner product can be
split over addition in its left argument (`inner_add_left`) and in its
right argument (`inner_add_right`). Applying those splitting rules
three times turns one inner product of sums into a sum of four inner
products of the individual vectors, and the `ring` tactic tidies the
result into the order shown. Humans would call this step "multiply it
out".

**Step 2: the cross terms vanish.**
The middle two terms, `⟪x, y⟫` and `⟪y, x⟫`, are called the cross
terms. The hypothesis `h` says `⟪x, y⟫ = 0` directly. For the other
one, the proof shows `⟪y, x⟫ = 0` as well:

```lean
have cross : ⟪y, x⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact h
```

Over the real numbers the inner product is symmetric: swapping the two
vectors does not change its value. That is `real_inner_comm`. After
rewriting with it, the goal is exactly the hypothesis `h`. This is the
step where the right angle does its work: perpendicularity is what
makes the cross terms zero, and with any other angle they would survive
and the theorem would fail (the leftover would be the extra term in the
law of cosines).

**Step 3: assemble.**
Finally the proof chains the pieces together with a `calc` block, which
is a calculation written as a chain of equalities, each with its own
justification:

```lean
calc ‖x + y‖ ^ 2 = ⟪x + y, x + y⟫_ℝ := norm_sq _
  _ = ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ := by
      rw [expand, h, cross]
      ring
  _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_sq, norm_sq]
```

In words: the squared length of `x + y` is the inner product
`⟪x + y, x + y⟫` (Step 0). Expanding it and deleting the two zero cross
terms leaves `⟪x, x⟫ + ⟪y, y⟫` (Steps 1 and 2). Converting back with
Step 0 gives `‖x‖ ^ 2 + ‖y‖ ^ 2`. Done.

**From vectors to triangles.**
The second theorem, `pythagoras_dist`, turns the vector statement into
the triangle statement. Given three points `p`, `q`, `r` with a right
angle at `p`, meaning `⟪q - p, r - p⟫ = 0`:

* The vector `q - p` is the first leg (the arrow from `p` to `q`), and
  `r - p` is the second leg.
* The hypotenuse vector `q - r` equals `(q - p) + (-(r - p))`: go from
  `q` back to `p`, then from `p` out to `r`. The Lean proof checks this
  vector arithmetic with the `abel` tactic, which verifies identities
  in additive groups.
* Negating a vector does not break perpendicularity, because
  `⟪x, -y⟫ = -⟪x, y⟫` (`inner_neg_right`), and `-0 = 0`. So the vector
  theorem applies to the two summands.
* Distances are lengths of difference vectors: `dist a b = ‖a - b‖`
  (`dist_eq_norm`), and the length of a leg does not depend on which
  way you traverse it (`norm_sub_rev`).

Putting those together gives `dist q r ^ 2 = dist p q ^ 2 + dist p r ^ 2`,
the theorem as Euclid would have recognized it. The third theorem,
`pythagoras_euclidean_plane`, is the same statement with the points
taken in the Euclidean plane specifically.

Note what the proof does not do: it never quotes Mathlib's own ready
made Pythagoras lemma. Every step is carried out from the basic
properties of the inner product, which are the splitting rules,
symmetry, and the link between inner products and lengths.

## 3. How Lean works: a beginner's guide

**What a proof assistant is.**
Lean is a proof assistant: a program that checks mathematical proofs
with total rigor. You state a theorem precisely, then build a proof,
and Lean verifies every single step. If any step does not follow, Lean
refuses to accept the proof and tells you where it got stuck. Unlike a
human referee, Lean never gets tired, never skims, and never accepts a
step because it looks plausible. A proof that Lean accepts is as close
to certainly correct as mathematics gets, because the checking is done
by a small, simple, heavily scrutinized core program called the kernel
(more on the kernel below). Lean is also a programming language, and
the same system is used to write ordinary software; here we only need
its proving side.

**Types and propositions.**
In Lean, everything has a type, which says what kind of thing it is.
The number `3` has type `ℕ` (natural numbers) or `ℝ` (real numbers)
depending on context. A vector `x` in our proof has type `E`, the inner
product space. Propositions, statements that can be true or false, are
also types. The proposition `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2` is a type,
and a proof of it is a term (a value) of that type, in the same way
that `3` is a value of type `ℕ`. This is why a theorem in Lean looks
like a definition: `theorem pythagoras ... : statement := proof`. You
can read it as "here is a value, called `pythagoras`, whose type is the
statement, and whose content is the proof". A false statement is an
empty type: nobody can produce a value of it, which is exactly why a
completed proof means the statement is true.

**Tactics.**
Writing out a whole proof as one giant term would be painful, so most
Lean proofs are written in tactic mode. A tactic proof works on a goal,
the statement you still have to prove, and each tactic transforms the
goal into simpler goals or closes it. The tactics used in this proof:

* `rw [h]` rewrites the goal using an equation `h`, replacing the left
  hand side of `h` by its right hand side everywhere it appears.
* `exact h` closes the goal when `h` is exactly a proof of it.
* `ring` proves identities that follow from the rules of arithmetic
  (commutativity, associativity, distributivity) by normalizing both
  sides.
* `abel` does the same job for additive groups, where the elements are
  vectors rather than numbers.
* `have name : statement := proof` proves a side fact and gives it a
  name, like a lemma inside the proof.
* `calc` organizes a chain of equalities so each link has its own
  justification.

Tactics are instructions for building the proof term. They are not
trusted: whatever term they build still has to pass the kernel.

**The kernel.**
The kernel is the small core of Lean that makes the final decision. A
tactic proof is elaborated into a complete proof term, and the kernel
checks that term from scratch, following a short list of fundamental
rules. Tactics, automation, and libraries can have bugs, but a bug
there can only make Lean reject valid proofs or fail to find them; it
cannot make the kernel accept an invalid proof, because the kernel
re-checks everything itself. At the end of our file, `#print axioms`
asks Lean to list the axioms the proofs depend on. The answer is the
three axioms that standard mathematics in Lean is built on: `propext`
(propositions that imply each other are equal), `Classical.choice`
(the axiom of choice), and `Quot.sound` (the rule that makes quotient
types work). Nothing else is assumed. In particular there is no
`sorry`, which is Lean's placeholder for "trust me, proof to come":
a proof containing `sorry` still compiles, but `#print axioms` exposes
it, because the proof then depends on an extra axiom `sorryAx`. Ours
does not.

**What Mathlib is.**
Mathlib is the community library of mathematics for Lean 4. It contains
hundreds of thousands of theorems and definitions, covering algebra,
analysis, geometry, number theory, topology, and much more, all checked
by the kernel in the same way as this file. Our proof uses a small
corner of it: the theory of inner product spaces, which supplies the
inner product `⟪x, y⟫`, the splitting and symmetry rules, and the fact
that `⟪x, x⟫` is the squared norm. Standing on Mathlib is what lets a
one page file prove a theorem about all inner product spaces at once,
instead of rebuilding mathematics from the axioms up. When you run
`lake exe cache get`, you download Mathlib already compiled, so checking
this file takes seconds rather than the hours a from-scratch build of
the whole library would need.

## 4. Where Lean is used beyond this theorem

* **Research mathematics.** Large modern results have been formalized
  in Lean with Mathlib, including a proof of the polynomial Freiman
  Ruzsa conjecture (a major result in additive combinatorics, proved on
  paper in 2023 and formalized in Lean within weeks by a team led by
  Terence Tao), the Liquid Tensor Experiment (formalizing a key result
  in Peter Scholze's condensed mathematics, a project Scholze himself
  proposed as a test of proof assistants), and Fermat's Last Theorem
  for regular primes, with a full formalization of Fermat's Last
  Theorem now in progress.
* **Software verification.** Lean is used to prove that programs do
  what they claim: that a compiler preserves the meaning of programs,
  that a cryptographic library computes the right function, that a
  smart contract cannot be drained by an attacker. Because Lean is also
  a programming language, the verified code and the runnable code can
  be the same artifact.
* **Hardware verification.** The same techniques apply to circuits:
  prove that a hardware design implements its specification for every
  possible input, rather than testing a sample of inputs.
* **Cryptography.** Formal proofs in Lean and its sibling proof
  assistants are used to check cryptographic constructions and
  implementations, where a single missed edge case can be catastrophic
  and testing alone cannot cover the space of attacks.
* **AI theorem proving.** Lean is the standard target for AI systems
  that discover proofs, because the kernel gives an instant, perfectly
  reliable score: the proof checks or it does not. Systems from
  research labs train on Mathlib and are benchmarked on Lean
  formalizations of competition and research problems.
* **Teaching.** Students in proof based courses use Lean to get instant
  feedback on their proofs: the system accepts a step only when it is
  genuinely justified, which turns proof writing into something closer
  to a game with a strict but fair referee.

## Files

* `Pythagoras.lean`: the proof (three theorems, one file).
* `lakefile.toml`, `lean-toolchain`: the project definition, pinning
  Lean 4.36.0 and Mathlib v4.36.0 so the result is reproducible.
* `README.md`: this document.
