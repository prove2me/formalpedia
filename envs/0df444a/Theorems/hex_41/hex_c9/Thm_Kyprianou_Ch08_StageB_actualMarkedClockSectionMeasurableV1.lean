-- Prove2me | Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
-- name    : Kyprianou.Ch08.StageB.actualMarkedClockSectionMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:54.480529+00:00
-- url     : https://prove2.me/theorems/41c9a82d-198e-5bef-b7c8-f038b090445b
-- title:
--   Actual Marked Clock Section Measurable
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_a3.hex_48.Thm_AvramDividend_Classical_avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualMarkedClockSectionMeasurableV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (E : Set ((ℝ≥0 × Ω) × ℝ)) (hE : MeasurableSet E) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
      (fun t => (t, Z t w))
    Measurable (fun w => N w {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}) := by sorry
