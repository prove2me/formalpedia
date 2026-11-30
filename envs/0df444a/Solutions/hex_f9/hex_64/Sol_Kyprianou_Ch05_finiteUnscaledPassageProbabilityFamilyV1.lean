-- Prove2me | solution 1 for Kyprianou.Ch05.finiteUnscaledPassageProbabilityFamilyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:44.22815+00:00
-- url     : https://prove2.me/submissions/aae19664-100f-4f4c-93da-dfcc0b6f3d99

import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Package the unscaled almost surely finite passage pair as a probability law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    ∃ M : Real → ProbabilityMeasure (Real × Real),
      ∀ x : Real, 0 < x →
        ((M x : Measure (Real × Real)) = Measure.map
          (fun w : Omega => (passageOvershoot Y death x w,
            passageUndershoot Y Yleft death x w)) P) ∧
        (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
          (∫ z, f z ∂(M x : Measure (Real × Real))) =
            passageTestExpectation P Y Yleft death x f) := by
  classical
  let Z : Real → Omega → Real × Real := fun x w =>
    (passageOvershoot Y death x w,passageUndershoot Y Yleft death x w)
  have hfin (x : Real) := unkilledPassageAlmostSureV1 P Y death hKilled
    hFiniteMean hPositiveMean x
  have hm (x : Real) (hx : 0 < x) : AEMeasurable (Z x) P :=
    unkilledPassagePairAEMeasurablePositiveV1 P Y Yleft death hKilled hLeft
      hFiniteMean hPositiveMean x hx
  let M : Real → ProbabilityMeasure (Real × Real) := fun x => if hx : 0 < x then
    ⟨Measure.map (Z x) P,Measure.isProbabilityMeasure_map (hm x hx)⟩
    else ⟨Measure.dirac (0,0),Measure.dirac.isProbabilityMeasure⟩
  refine ⟨M,?_⟩
  intro x hx
  have hM : (M x : Measure (Real × Real)) = Measure.map (Z x) P := by
    simp [M,hx]
  refine ⟨hM,?_⟩
  intro f hf
  rw [hM,integral_map (hm x hx) hf.1.aestronglyMeasurable]
  unfold passageTestExpectation
  apply integral_congr_ae
  filter_upwards [hfin x] with w hw
  simp only [if_pos hw,Z]
