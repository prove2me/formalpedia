-- Prove2me | solution 1 for BareFunction.memLp_pi_component
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:33:24.418353+00:00
-- url     : https://prove2.me/submissions/603966ac-ed79-43b8-970c-57d2cdd2bc83

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Theorems.hex_ec.hex_cc.Thm_BareFunction_aestronglyMeasurable_pi_component
import Theorems.hex_6d.hex_dd.Thm_BareFunction_eLpNorm_pi_component_le

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
namespace BareFunction
theorem _root_.solution
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (hF : MemLp F p μ) (i : Fin d) :
    MemLp (fun x => F x i) p μ :=
  ⟨aestronglyMeasurable_pi_component hF.aestronglyMeasurable i,
   lt_of_le_of_lt (eLpNorm_pi_component_le i) hF.eLpNorm_lt_top⟩
end BareFunction
