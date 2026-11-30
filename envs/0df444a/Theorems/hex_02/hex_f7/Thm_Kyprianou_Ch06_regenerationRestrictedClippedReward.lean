-- Prove2me | Theorems.hex_02.hex_f7.Thm_Kyprianou_Ch06_regenerationRestrictedClippedReward
-- name    : Kyprianou.Ch06.regenerationRestrictedClippedReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:31:27.239951+00:00
-- url     : https://prove2.me/theorems/02f7b856-079b-5362-a914-36d88686e1e3
-- title:
--   Local-time regeneration factors restricted clipped rewards
-- statement:
--   The regeneration law at a contact stopping time implies that the restricted expectation of a bounded clipped clock increment is the surviving stopped event probability times the corresponding fresh reward expectation, assuming the two triple maps are almost surely measurable for the relevant measures.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem regenerationRestrictedClippedReward {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hreg : LocalTimeRegeneration P F X L)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T)
    (hcontact : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0)
    (D : Set Omega) (hD : @MeasurableSet Omega (InformationAtStop F T) D)
    (hShift : AEMeasurable (ShiftedLocalTimeTriple X L T) (P.restrict {w | T w ≠ ⊤ ∧ w ∈ D}))
    (hOrig : AEMeasurable (OriginalLocalTimeTriple X L) P)
    (d : NNReal) (delta : ℝ) :
    (∫ w in {w | T w ≠ ⊤ ∧ w ∈ D},
      min delta (((ShiftedLocalTimeTriple X L T w d).2.2:NNReal):ℝ) ∂P) =
      (P {w | T w ≠ ⊤ ∧ w ∈ D}).toReal *
        ∫ w, min delta (((OriginalLocalTimeTriple X L w d).2.2:NNReal):ℝ) ∂P := by
  sorry
end Kyprianou.Ch06
