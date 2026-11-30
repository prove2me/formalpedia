-- Prove2me | Theorems.hex_18.hex_ae.Thm_Kyprianou_Ch06_Bridges_stoppedClockBoundInformationAtStopV2
-- name    : Kyprianou.Ch06.Bridges.stoppedClockBoundInformationAtStopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:38:35.168762+00:00
-- url     : https://prove2.me/theorems/18ae59a8-73c8-5d3e-9e6b-1d9505a9e254
-- title:
--   Clock value bound is observable at a stopping epoch
-- statement:
--   An adapted monotone right-continuous clock in a complete filtration has its stopped-value bound measurable at a stopping epoch. Approximate the value from the right by countably many observations before each deterministic horizon, including the horizon itself.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- For an adapted increasing right-continuous clock, its value on a finite
stopping epoch is observable in the information sigma-algebra at that epoch. -/
theorem Kyprianou.Ch06.Bridges.stoppedClockBoundInformationAtStopV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal) (T : Omega → WithTop NNReal)
    (hF : IsFiltration F) (hT : IsStopTime F T)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hGood : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (K : NNReal) :
    @MeasurableSet Omega (InformationAtStop F T)
      {w | L ((T w).untopD 0) w ≤ K} := by
  sorry
