-- Prove2me | solution 1 for UnitaryProducts.PaperProof.signed_clock_error_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:19.530351+00:00
-- url     : https://prove2.me/submissions/094678e8-3745-492c-9b4f-37f6cea77a06

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_43.hex_c9.Thm_UnitaryProducts_PaperProof_signed_clock_error_periodic
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    (∫ x in (0 : ℝ)..1, (UnitStepsProse.clock x : ℝ) - x) = 0 := by
  have hp := signed_clock_error_periodic.intervalIntegral_add_eq 0 (-1 / 2)
  norm_num at hp
  rw [hp]
  have he : (∫ x in (-1 / 2 : ℝ)..(1 / 2), (UnitStepsProse.clock x : ℝ) - x) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), -x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with x hx
    intro hmem
    rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hmem
    have hq : UnitStepsProse.clock x = 0 := by
      rw [UnitStepsProse.clock, Int.floor_eq_iff]
      norm_num
      constructor <;> linarith [hmem.1, hmem.2, lt_of_le_of_ne hmem.2 hx]
    simp [hq]
  rw [show (-(1 / 2) : ℝ) = -1 / 2 by ring, he, intervalIntegral.integral_neg, integral_id]
  norm_num
end UnitaryProducts.PaperProof
