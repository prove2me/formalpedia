-- Prove2me | solution 1 for OlevskiiGram.abs_add_mul_le_one_of_abs_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:50:00.671183+00:00
-- url     : https://prove2.me/submissions/c7bb2c8f-bcb5-4d5c-b649-eace2f7c4b1f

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

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution {u v : ℝ} (hu : |u| < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → |u + t * v| ≤ 1 := by
  let δ : ℝ := (1 - |u|) / (|v| + 1)
  have hnum : 0 < 1 - |u| := by linarith
  have hden : 0 < |v| + 1 := by positivity
  refine ⟨δ, div_pos hnum hden, ?_⟩
  intro t ht
  have hvfrac : δ * |v| ≤ 1 - |u| := by
    dsimp [δ]
    have hle : |v| / (|v| + 1) ≤ 1 := by
      rw [div_le_one hden]
      linarith [abs_nonneg v]
    have hnum_nonneg : 0 ≤ 1 - |u| := le_of_lt hnum
    calc
      (1 - |u|) / (|v| + 1) * |v|
          = (1 - |u|) * (|v| / (|v| + 1)) := by ring
      _ ≤ (1 - |u|) * 1 := by
          exact mul_le_mul_of_nonneg_left hle hnum_nonneg
      _ = 1 - |u| := by ring
  calc
    |u + t * v| ≤ |u| + |t * v| := abs_add_le _ _
    _ = |u| + |t| * |v| := by rw [abs_mul]
    _ ≤ |u| + δ * |v| := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (abs_nonneg v))
    _ ≤ |u| + (1 - |u|) := by
        exact add_le_add le_rfl hvfrac
    _ = 1 := by ring
end OlevskiiGram
