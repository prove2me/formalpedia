-- Prove2me | solution 1 for Kyprianou.Ch05.finiteScaledUpperTailRectangleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:59:55.428034+00:00
-- url     : https://prove2.me/submissions/24894e3f-5b89-41c5-8f15-34b4172c2fbf

import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Upper-tail rectangle of a finite passage map is the positive joint passage kernel. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x a b c : Real) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hm : AEMeasurable (fun w : Omega => (passageOvershoot Y death x w / x,
      passageUndershoot Y Yleft death x w / x)) P) :
    (Measure.map (fun w : Omega => (passageOvershoot Y death x w / x,
      passageUndershoot Y Yleft death x w / x)) P) (Ioi a ×ˢ Ico b c) =
      jumpPotentialKernel (U 0) Pi x (Ioi (a*x)) (Ico (b*x) (c*x)) := by
  have hA : Ioi (a*x) ⊆ Ioi (0 : Real) := Ioi_subset_Ioi (mul_pos ha hx).le
  have hB : Ico (b*x) (c*x) ⊆ Icc (0 : Real) x := by
    intro z hz
    exact ⟨(mul_nonneg hb.le hx.le).trans hz.1,by nlinarith [hz.2]⟩
  rw [← killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential
    x hx _ _ measurableSet_Ioi measurableSet_Ico hA hB]
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_Ioi.prod measurableSet_Ico)]
  unfold positiveJointPassageLaw
  apply measure_congr
  filter_upwards [hFinite] with w hw
  change (a < passageOvershoot Y death x w / x ∧
    b ≤ passageUndershoot Y Yleft death x w / x ∧
      passageUndershoot Y Yleft death x w / x < c) =
    (PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      a*x < passageOvershoot Y death x w ∧
      b*x ≤ passageUndershoot Y Yleft death x w ∧
      passageUndershoot Y Yleft death x w < c*x)
  rw [lt_div_iff₀ hx,le_div_iff₀ hx,div_lt_iff₀ hx]
  apply propext
  constructor
  · intro h
    exact ⟨hw,(mul_pos ha hx).trans h.1,h⟩
  · exact fun h => h.2.2
