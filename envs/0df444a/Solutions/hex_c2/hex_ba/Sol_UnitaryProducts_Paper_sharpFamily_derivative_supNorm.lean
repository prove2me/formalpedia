-- Prove2me | solution 1 for UnitaryProducts.Paper.sharpFamily_derivative_supNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:40.036268+00:00
-- url     : https://prove2.me/submissions/a51b69a7-afec-4a8b-b9c7-fcaff6dfd437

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


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
namespace UnitaryProducts.Paper
end UnitaryProducts.Paper
namespace UnitaryProducts.Prose
open UnitaryProducts.Paper
end UnitaryProducts.Prose
namespace UnitaryProducts.Paper
open UnitaryProducts.Prose
private theorem norm_sharpZ : ‖Matrix.diagonal ![(1 : ℂ), -1]‖ = 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(1 : ℂ), -1] : Fin 2 → ℂ) 0
private theorem hasDerivAt_sharpFamily (s : ℝ) :
    HasDerivAt sharpFamily ((2 * s) • Matrix.diagonal ![(1 : ℂ), -1]) s := by
  unfold sharpFamily
  refine ((hasDerivAt_pow 2 s).smul_const (Matrix.diagonal ![(1 : ℂ), -1])).congr_deriv ?_
  simp
private theorem derivWithin_sharpFamily {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin sharpFamily (Icc (0 : ℝ) 1) s = (2 * s) • Matrix.diagonal ![(1 : ℂ), -1] :=
  (hasDerivAt_sharpFamily s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose
namespace UnitaryProducts.Paper
theorem _root_.solution :
    unitSupNorm (derivWithin sharpFamily (Icc (0 : ℝ) 1)) = 2 := by
  have hnorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖derivWithin sharpFamily (Icc (0 : ℝ) 1) s‖ = 2 * s := by
    rw [derivWithin_sharpFamily hs, norm_smul, norm_sharpZ, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs.1)]
  apply le_antisymm
  · exact csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
      (forall_mem_image.mpr fun s hs ↦ (hnorm s hs).trans_le (by linarith [hs.2]))
  · have hmem : (2 : ℝ) ∈ (fun s ↦ ‖derivWithin sharpFamily (Icc (0 : ℝ) 1) s‖) ''
        Icc (0 : ℝ) 1 := ⟨1, by norm_num, by simpa only [mul_one] using hnorm 1 (by norm_num)⟩
    exact le_csSup ⟨2, forall_mem_image.mpr fun s hs ↦
      (hnorm s hs).trans_le (by linarith [hs.2])⟩ hmem
end UnitaryProducts.Paper
