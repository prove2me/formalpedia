-- Prove2me | solution 1 for UnitaryProducts.Paper.sum_sq_div_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:43.705914+00:00
-- url     : https://prove2.me/submissions/925291a4-c803-4c74-b4c7-0dfb9f70e5c5

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose
namespace UnitaryProducts.Paper
theorem _root_.solution {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ Finset.range N, ((j : ℝ) / N) ^ 2 = N / 3 - 1 / 2 + 1 / (6 * N) := by
  have h6 : ∀ n : ℕ, 6 * ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ j ∈ Finset.range N, ((j : ℝ) / N) ^ 2 =
      (∑ j ∈ Finset.range N, (j : ℝ) ^ 2) / N ^ 2 := by
    simp [div_pow, Finset.sum_div]
  rw [hsum, show ∑ j ∈ Finset.range N, (j : ℝ) ^ 2 = ((N : ℝ) - 1) * N * (2 * N - 1) / 6 by
    linarith [h6 N]]
  field_simp
  ring
end UnitaryProducts.Paper
