-- Prove2me | Theorems.hex_0e.hex_84.Thm_Kyprianou_Ch06_Bridges_firstClockIncreaseStoppingTimeV2
-- name    : Kyprianou.Ch06.Bridges.firstClockIncreaseStoppingTimeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:31:34.843651+00:00
-- url     : https://prove2.me/theorems/0e84bd27-eb00-56f6-8a37-c806c39fb999
-- title:
--   First clock increase above the observed local time is a stopping time
-- statement:
--   The strict inverse evaluated at the clock value at deterministic time n is a stopping time in a complete right-continuous filtration when the adapted clock is almost surely monotone.
-- source:
--   Kyprianou (2006), Theorem 6.15 and Lemma 6.9

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The first strict increase above the adapted clock value at a deterministic time n is a stopping time. -/
theorem Kyprianou.Ch06.Bridges.firstClockIncreaseStoppingTimeV2
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (P : Measure Omega) (hM : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) (n : NNReal) :
    IsStopTime F (fun w => excursionInverseClockV2 L (L n w) w) := by
  sorry
