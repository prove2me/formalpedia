-- Prove2me | solution 1 for UnitaryProducts.PaperProof.square_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:36.707596+00:00
-- url     : https://prove2.me/submissions/f803e81e-c00f-4bb3-b165-baa83f99b1df

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_c3.hex_28.Thm_UnitaryProducts_PaperProof_arctan_antiderivative
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
public import Theorems.hex_c1.hex_8e.Thm_UnitaryProducts_walkLogSlope_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v) = walkLogSlope w := by
  by_cases hz : w = 0
  · subst w
    norm_num [radius, walkLogSlope_zero]
  · have hp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hz)
    have hcont : Continuous (fun v : ℝ ↦ 1 / (2 * radius w v)) :=
      continuous_const.div (by unfold radius; fun_prop)
        (fun v ↦ mul_ne_zero (by norm_num) (radius_pos hw0 hw v).ne')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1)
      (fun v _ ↦ arctan_antiderivative hp hw v) (hcont.intervalIntegrable _ _)
    have hid (v : ℝ) : 1 / (2 * radius w v) = (1 / 2 : ℝ) * (1 / radius w v) := by ring
    simp_rw [hid] at hFTC
    rw [intervalIntegral.integral_const_mul] at hFTC
    rw [hFTC]
    simp only [one_mul, neg_one_mul, Real.arctan_neg]
    rw [Real.arctan_tan (by linarith [pi_pos]) (by linarith),
      ← walkLogSlope_closed hw0 hw, if_neg hz]
    ring
end UnitaryProducts.PaperProof
