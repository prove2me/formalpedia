-- Prove2me | solution 1 for HansonWright.offDiagonal_small_two_mul_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:21.852149+00:00
-- url     : https://prove2.me/submissions/48fbf029-e9e5-49cf-8d3d-55ae9e25a3ec

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_81.hex_09.Thm_HansonWright_abs_mul_le_inv_two_of_abs_le
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {K C op l : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hop : 0 < op)
    (hC_sq : 16 * exp 1 ≤ C ^ 2)
    (hl : |l| ≤ (2 * C * K ^ 2 * op)⁻¹) :
    (K ^ 2 * (4 * (2 * l)) ^ 2 / 2) * K ^ 2 * op ^ 2 * exp 1 ≤ 1 / 2 := by
  let a : ℝ := K ^ 2 * op
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hscale : |l| * a ≤ 1 / (2 * C) := by
    have hden_eq : 2 * C * a = 2 * C * K ^ 2 * op := by
      dsimp [a]
      ring
    have hl_a : |l| ≤ (2 * C * a)⁻¹ := by
      rw [hden_eq]
      exact hl
    exact abs_mul_le_inv_two_of_abs_le (a := a) (C := C) (l := l) ha hC hl_a
  have hscale_sq :
      (|l| * a) ^ 2 ≤ (1 / (2 * C)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hscale
  have hsq_eq : (|l| * a) ^ 2 = l ^ 2 * K ^ 4 * op ^ 2 := by
    dsimp [a]
    rw [mul_pow, sq_abs]
    ring
  have hcore : l ^ 2 * K ^ 4 * op ^ 2 ≤ (1 / (2 * C)) ^ 2 := by
    rw [← hsq_eq]
    exact hscale_sq
  calc
    (K ^ 2 * (4 * (2 * l)) ^ 2 / 2) * K ^ 2 * op ^ 2 * exp 1
        = 32 * exp 1 * (l ^ 2 * K ^ 4 * op ^ 2) := by ring
    _ ≤ 32 * exp 1 * ((1 / (2 * C)) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 8 * exp 1 / C ^ 2 := by
      field_simp [hC.ne']
      ring
    _ ≤ 1 / 2 := by
      have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
      rw [div_le_iff₀ hC2_pos]
      nlinarith [hC_sq]
end HansonWright
