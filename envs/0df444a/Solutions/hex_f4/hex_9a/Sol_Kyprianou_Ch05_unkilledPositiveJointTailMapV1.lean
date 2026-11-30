-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPositiveJointTailMapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:28:23.634851+00:00
-- url     : https://prove2.me/submissions/c53f8b88-c88b-4287-890a-4300e3e3550b

import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib.MeasureTheory.Measure.Map
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Identify the positive joint tail of the unkilled passage pair law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x a b : Real) (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hm : AEMeasurable (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P) :
    (Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P) (Ioi a ×ˢ Ioi b) =
      jumpPotentialKernel (U 0) Pi x (Ioi a) (Ioi b ∩ Icc 0 x) := by
  have hA : Ioi a ⊆ Ioi (0 : Real) := Ioi_subset_Ioi ha.le
  have hB : Ioi b ∩ Icc 0 x ⊆ Icc 0 x := inter_subset_right
  rw [← killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential
    x hx _ _ measurableSet_Ioi (measurableSet_Ioi.inter measurableSet_Icc) hA hB]
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_Ioi.prod measurableSet_Ioi)]
  unfold positiveJointPassageLaw
  apply measure_congr
  filter_upwards [hFinite, unkilledFinitePassageBoundaryAEV1 P Y Yleft death
    hKilled hLeft x hx] with w hw hboundary
  have hl := (hboundary hw).2.2
  have hu : passageUndershoot Y Yleft death x w ∈ Icc 0 x := by
    change x - Yleft (passageFiniteTime Y death x w) w ∈ Icc 0 x
    exact ⟨sub_nonneg.mpr hl.2, sub_le_self _ hl.1⟩
  change (a < passageOvershoot Y death x w ∧ b < passageUndershoot Y Yleft death x w) =
    (PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      a < passageOvershoot Y death x w ∧
      b < passageUndershoot Y Yleft death x w ∧ passageUndershoot Y Yleft death x w ∈ Icc 0 x)
  apply propext
  constructor
  · intro h
    exact ⟨hw, ha.trans h.1, h.1, h.2, hu⟩
  · intro h
    exact ⟨h.2.2.1, h.2.2.2.1⟩
