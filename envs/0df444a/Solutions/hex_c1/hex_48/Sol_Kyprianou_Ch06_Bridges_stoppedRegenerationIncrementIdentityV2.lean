-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedRegenerationIncrementIdentityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:50:07.366754+00:00
-- url     : https://prove2.me/submissions/6c771047-c894-4d80-a772-10c576a12200

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The full path regeneration law gives the scalar positive-increment
identity at every finite maximum-contact stopping time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (T : Omega → WithTop NNReal) (hReg : LocalTimeRegeneration P F X L)
    (hT : IsStopTime F T)
    (hContact : P {w | T w ≠ ⊤ ∧
      X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w} = 0)
    (A : Set Omega) (hA : @MeasurableSet Omega (InformationAtStop F T) A)
    (u delta : NNReal) :
    P {w | T w ≠ ⊤ ∧ w ∈ A ∧
      delta ≤ L ((T w).untopD 0+u) w - L ((T w).untopD 0) w} =
    P {w | T w ≠ ⊤ ∧ w ∈ A} *
      P {w | delta ≤ L u w - L 0 w} := by
  let B : Set (NNReal → Real × Real × NNReal) := {f | delta ≤ (f u).2.2}
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_snd.comp
      (measurable_snd.comp (measurable_pi_apply u)))
  have h := hReg T hT hContact A hA B hB
  have hs : {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} =
      {w | T w ≠ ⊤ ∧ w ∈ A ∧
        delta ≤ L ((T w).untopD 0+u) w - L ((T w).untopD 0) w} := by
    ext w
    by_cases hw : T w = ⊤ <;> simp [B, ShiftedLocalTimeTriple, hw]
  have ho : {w | OriginalLocalTimeTriple X L w ∈ B} =
      {w | delta ≤ L u w - L 0 w} := by
    rfl
  rw [hs, ho] at h
  exact h
