-- Prove2me | solution 1 for OlevskiiGram.inactiveConstraint_has_room
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:48.709619+00:00
-- url     : https://prove2.me/submissions/ad6bdef2-eed9-4668-814c-adefcb44651d

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_dc.hex_b5.Thm_OlevskiiGram_abs_add_mul_le_one_of_abs_lt_one

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ) (x h : n → ℝ) {j : ι}
    (hj : |realDot x (a j)| < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → |realDot (x + t • h) (a j)| ≤ 1 := by
  rcases abs_add_mul_le_one_of_abs_lt_one
      (u := realDot x (a j)) (v := realDot h (a j)) hj with
    ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, ?_⟩
  intro t ht
  have hdot :
      realDot (x + t • h) (a j) =
        realDot x (a j) + t * realDot h (a j) := by
    rw [realDot_add, realDot_smul]
  rw [hdot]
  exact hδ t ht
end OlevskiiGram
