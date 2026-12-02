-- Prove2me | solution 1 for UnitaryProducts.Prose.full_cell_clock_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:07.110246+00:00
-- url     : https://prove2.me/submissions/53277929-c89b-42b7-aa2a-abb90e87fb67

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_8e.hex_dc.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_eq_of_abs_sub_lt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse MeasureTheory Set
namespace UnitaryProducts.Prose
theorem _root_.solution (j : ℤ) :
    (∫ t in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), t - (clock t : ℝ)) = 0 := by
  have he : (∫ t in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), t - (clock t : ℝ)) =
      ∫ t in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), t - (j : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne ((j : ℝ) + 1 / 2)] with t ht
    intro hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have habs : |t - (j : ℝ)| < 1 / 2 := abs_lt.mpr
      ⟨by linarith [hmem.1], by
        rcases lt_or_eq_of_le hmem.2 with h | h
        · linarith
        · exact (ht h).elim⟩
    rw [clock_eq_of_abs_sub_lt habs]
  rw [he, intervalIntegral.integral_sub
    (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (j : ℝ))
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
end UnitaryProducts.Prose
