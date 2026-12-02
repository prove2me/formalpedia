-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hamiltonianEnergy_pi_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:38.787415+00:00
-- url     : https://prove2.me/submissions/72600499-3ce5-4872-bf73-be37ccec5ca6

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Theorems.hex_f0.hex_12.Thm_UnitaryProducts_PaperProof_products_pi_decimal_coefficients
public import Theorems.hex_70.hex_2a.Thm_UnitaryProducts_Corrector_frameBound_center_pi
public import Theorems.hex_38.hex_1f.Thm_UnitaryProducts_Corrector_frameBound_frameLip_pi
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_55.hex_e8.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_eq_of_hasDerivWithinAt
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L : ℝ} (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    hamiltonianEnergy π L H ≤ (116 / 1000 : ℝ) * unitSupNorm Hd +
      (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * unitSupNorm Hd ^ 2 := by
  have hL : 0 ≤ L := by
    have h := hlip 0 (by norm_num) 1 (by norm_num)
    simp only [sub_zero, abs_one, mul_one] at h
    exact (norm_nonneg _).trans h
  have hw : π < 2 * π := by linarith [pi_pos]
  rw [hamiltonianEnergy_eq_of_hasDerivWithinAt π L H Hd hd,
    cellConstant_eq_frameBound pi_pos.le hw, paperFrameMult_eq_series pi_pos.le hw,
    paperFrameMult_deriv_eq_series pi_pos.le hw, frameBound_center_pi,
    frameBound_frameLip_pi.1, frameBound_frameLip_pi.2]
  have hc : ContinuousOn Hd (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le hlip
  have hzero := norm_le_unitSupNorm hc (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hone := norm_le_unitSupNorm hc (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hD : 0 ≤ unitSupNorm Hd := (norm_nonneg _).trans hzero
  have hc₀ : 0 ≤ 1 / (2 * π) - 1 / π ^ 2 := by
    rw [← frameBound_center_pi]
    exact UnitStepsProse.center_bound_nonneg pi_pos.le hw
  obtain ⟨hc0, hcL, hcb⟩ := products_pi_decimal_coefficients
  have hends :
      (1 / (2 * π) - 1 / π ^ 2) * (‖Hd 0‖ + ‖Hd 1‖) ≤
        (116 / 1000 : ℝ) * unitSupNorm Hd := by
    calc
      _ ≤ (1 / (2 * π) - 1 / π ^ 2) * (unitSupNorm Hd + unitSupNorm Hd) :=
        mul_le_mul_of_nonneg_left (add_le_add hzero hone) hc₀
      _ = (2 * (1 / (2 * π) - 1 / π ^ 2)) * unitSupNorm Hd := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc0.le hD
  have hcoeff := add_le_add (add_le_add hends (mul_le_mul_of_nonneg_right hcL.le hL))
    (mul_le_mul_of_nonneg_right hcb.le (sq_nonneg (unitSupNorm Hd)))
  refine Eq.trans_le ?_ hcoeff
  ring
end UnitaryProducts.PaperProof
