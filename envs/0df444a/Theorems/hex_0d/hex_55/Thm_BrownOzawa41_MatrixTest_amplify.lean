-- Prove2me | Theorems.hex_0d.hex_55.Thm_BrownOzawa41_MatrixTest_amplify
-- name    : BrownOzawa41.MatrixTest.amplify
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:15.650149+00:00
-- url     : https://prove2.me/theorems/0d5566a4-0d81-57fe-9182-b72b77e7c578
-- title:
--   A positive, bimodular, self-adjoint map is completely positive
-- statement:
--   Let $A, B$ be unital C\*-algebras with their C\*-orders, $E : B \to A$ continuous linear and $\iota : A \to B$ star-preserving, with $E(b^*) = E(b)^*$, $E(b) \ge 0$ for $b \ge 0$, and $E(\iota(a)\, b\, \iota(c)) = a E(b) c$ for all $a, c \in A$, $b \in B$. Then for every finite index type $n$ and every positive $M \in M_n(B)$ (as a C\*-matrix), the matrix $(E(M_{ij}))_{ij}$ is positive in $M_n(A)$; i.e. $E$ is completely positive.
--
--   _Role:_ the complete positivity step in Proposition 4.1.9.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9 (the canonical conditional expectation on a reduced crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

open BrownOzawa41
open scoped CStarAlgebra
open CStarMatrix
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

theorem BrownOzawa41.MatrixTest.amplify (E : B →L[ℂ] A) (ι : A → B) (hs : ∀ a, ι (star a) = star (ι a))
    (he : ∀ b, E (star b) = star (E b)) (hp : ∀ b, 0 ≤ b → 0 ≤ E b)
    (hb : ∀ b a c, E (ι a * b * ι c) = a * E b * c)
    (M : CStarMatrix n n B) (hm : 0 ≤ M) : 0 ≤ M.map E := by sorry
