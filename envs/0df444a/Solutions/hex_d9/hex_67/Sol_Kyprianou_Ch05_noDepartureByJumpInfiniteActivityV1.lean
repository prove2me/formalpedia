-- Prove2me | solution 1 for Kyprianou.Ch05.noDepartureByJumpInfiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:21.54073+00:00
-- url     : https://prove2.me/submissions/664a8a8a-12a6-473e-9c60-1fc4edc991e1

import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_93.hex_1e.Thm_Kyprianou_Ch05_killedSubordinatorPotentialLattice
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_53.hex_88.Thm_Kyprianou_Ch05_creepingZeroUndershootKernelV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Use the existing joint passage law and atomless potential to exclude a jump whose left endpoint is the prescribed level. This complements M8's exclusion of exact right-endpoint landing. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) (x : ℝ) (hx : 0 < x) :
    P {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w = 0} = 0 := by
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P Y death eta hKilled
  have hatom := (killedSubordinatorPotentialLattice P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hU).1 hInfinite 0 le_rfl x
  have hB : ({0} : Set ℝ) ⊆ Icc 0 x := by
    intro z hz
    have he : z = 0 := hz
    rw [he]
    exact ⟨le_rfl,hx.le⟩
  have he := killedJointPassageKernel P Y Yleft death eta d Pi Phi hKilled hTriplet
    hLaplaceLaw hLeft U hU x hx (Ioi 0) {0} measurableSet_Ioi
    (measurableSet_singleton _) Subset.rfl hB
  have he' : P {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w = 0} =
      positiveJointPassageLaw P Y Yleft death x (Ioi 0) {0} := by
    unfold positiveJointPassageLaw
    congr 1
    ext w
    simp [and_assoc]
  rw [he',he]
  exact creepingZeroUndershootKernelV1 (U 0) Pi x hatom

