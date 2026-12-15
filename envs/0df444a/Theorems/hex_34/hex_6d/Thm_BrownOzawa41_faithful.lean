-- Prove2me | Theorems.hex_34.hex_6d.Thm_BrownOzawa41_faithful
-- name    : BrownOzawa41.faithful
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:57.730484+00:00
-- url     : https://prove2.me/theorems/346dad67-e011-5b87-b9fc-14935b61cbf7
-- title:
--   The expectation is faithful on the skew group ring
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. $A$ carries its C\*-algebra order (`StarOrderedRing`). For $x \in A[G]$: $E(x x^\dagger) = 0$ if and only if $x = 0$.
--
--   _Role:_ Section 4.1 (the canonical conditional expectation on a discrete crossed product).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa41.faithful (x : SkewMonoidAlgebra A G) : expect (x * adj x) = 0 ↔ x = 0 := by sorry
