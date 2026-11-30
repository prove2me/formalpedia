-- Prove2me | solution 1 for ShiftExample.norm_testOutput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:34.458785+00:00
-- url     : https://prove2.me/submissions/5eddb94e-f56a-4709-8984-c464995eceb6

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_ff.hex_f8.Thm_ShiftExample_p_ne_zero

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
theorem _root_.solution (hp : p ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    ‖testOutput p t‖ = t ^ (1 / p.toReal) := by
  rw [testOutput, norm_indicatorConstLp p_ne_zero hp, norm_one, one_mul, measureReal_def,
    muPlus_Ioc, ENNReal.toReal_ofReal ht]
end ShiftExample
