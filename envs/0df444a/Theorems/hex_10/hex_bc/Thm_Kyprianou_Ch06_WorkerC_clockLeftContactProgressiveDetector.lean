-- Prove2me | Theorems.hex_10.hex_bc.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactProgressiveDetector
-- name    : Kyprianou.Ch06.WorkerC.clockLeftContactProgressiveDetector
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:08:59.287857+00:00
-- url     : https://prove2.me/theorems/10bc3b3e-6488-5b8d-b537-ff49401e1717
-- title:
--   Progressive left-support detector for continuous local time
-- statement:
--   An adapted clock admits a jointly and progressively measurable left-support detector in its original filtration. On every continuous clock path supported at the running maximum of a right-continuous locally bounded path, the detector differs from true maximum contact only at countably many times.
-- source:
--   Kyprianou Chapter 6, occupation and continuous local time

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The left-support detector is progressively measurable in the raw filtration.
On good paths it differs from the true contact set only countably. -/

theorem Kyprianou.Ch06.WorkerC.clockLeftContactProgressiveDetector {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t)) :
    ∃ C : Set (NNReal × Omega), MeasurableSet C ∧
      (∀ t, @MeasurableSet Omega (F t) {w | (t,w) ∈ C}) ∧
      (∀ t, @MeasurableSet (NNReal × Omega)
        (@MeasurableSpace.prod NNReal Omega inferInstance (F t))
        {z | z.1 ≤ t ∧ z ∈ C}) ∧
      ∀ w, (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) →
        (∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) →
        Continuous (fun t => L t w) → HasLocalTimeSupportAtMaximum X L w →
        (({t | (t,w) ∈ C} \ MaximumContactTimes X w) ∪
          (MaximumContactTimes X w \ {t | (t,w) ∈ C})).Countable := by
  sorry
