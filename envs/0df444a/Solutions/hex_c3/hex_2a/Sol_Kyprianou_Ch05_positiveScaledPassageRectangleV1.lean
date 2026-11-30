-- Prove2me | solution 1 for Kyprianou.Ch05.positiveScaledPassageRectangleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:29:34.052806+00:00
-- url     : https://prove2.me/submissions/8181a62f-0669-4b12-88e6-4b21bca36d87

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Scaled passage rectangle law on the conull positive passage event. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (x : Real) (hx : 0 < x)
    (hFull : ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x)
    (hm : AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.map (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P
      (A ×ˢ B) =
    positiveJointPassageLaw P Y Yleft death x
      ((fun u : Real => u/x) ⁻¹' (A ∩ Ioi 0))
      ((fun y : Real => y/x) ⁻¹' (B ∩ Ioc 0 1)) := by
  rw [Measure.map_apply_of_aemeasurable hm (hA.prod hB)]
  unfold positiveJointPassageLaw
  apply measure_congr
  filter_upwards [hFull] with w hw
  apply propext
  have ho : 0 < passageOvershoot Y death x w / x := div_pos hw.2.1 hx
  have hu : passageUndershoot Y Yleft death x w / x ∈ Ioc 0 1 :=
    ⟨div_pos hw.2.2.2.1 hx, (div_le_iff₀ hx).2 (by simpa using hw.2.2.2.2)⟩
  change (passageOvershoot Y death x w / x ∈ A ∧
      passageUndershoot Y Yleft death x w / x ∈ B) ↔
    (PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      (passageOvershoot Y death x w / x ∈ A ∧
        passageOvershoot Y death x w / x ∈ Ioi 0) ∧
      (passageUndershoot Y Yleft death x w / x ∈ B ∧
        passageUndershoot Y Yleft death x w / x ∈ Ioc 0 1))
  simp only [hw.1, hw.2.1, true_and, mem_Ioi.mpr ho, hu, and_true]
