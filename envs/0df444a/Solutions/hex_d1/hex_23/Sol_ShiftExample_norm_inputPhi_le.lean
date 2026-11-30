-- Prove2me | solution 1 for ShiftExample.norm_inputPhi_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:57.647961+00:00
-- url     : https://prove2.me/submissions/b3cf1e94-be2a-401c-ad2b-ab6472b68caf

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_3a.hex_3e.Thm_ShiftExample_norm_op_le

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (t : ℝ) : ‖inputPhi p t‖ ≤ 1 :=
  norm_op_le (Measure.measurePreserving_sub_left volume t) measurableSet_Ioc
end ShiftExample
