-- Prove2me | solution 1 for UnitaryProducts.PaperProof.signed_clock_error_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:42.446311+00:00
-- url     : https://prove2.me/submissions/c858ba2d-cd8c-4785-bba5-f5e2fbf5cdee

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_17.hex_98.Thm_UnitaryProducts_Paper_UnitStepsProse_abs_clock_sub_le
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
theorem _root_.solution (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (UnitStepsProse.clock x : ℝ) - x) volume a b := by
  apply (intervalIntegrable_const :
    IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume a b).mono_fun'
  · have hm : Measurable (fun x : ℝ ↦ (UnitStepsProse.clock x : ℝ) - x) := by
      unfold UnitStepsProse.clock; fun_prop
    exact hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using UnitStepsProse.abs_clock_sub_le x
end UnitaryProducts.PaperProof
