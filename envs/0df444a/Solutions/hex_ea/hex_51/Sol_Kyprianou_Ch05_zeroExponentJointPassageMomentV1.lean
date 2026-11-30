-- Prove2me | solution 1 for Kyprianou.Ch05.zeroExponentJointPassageMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:23:56.324471+00:00
-- url     : https://prove2.me/submissions/f50c1c63-a455-4b72-bf5b-2d815a157261

import Theorems.hex_1c.hex_0d.Thm_Kyprianou_Ch05_unkilledZeroExponentForcesAllZeroV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- All finite passage moments vanish for the zero unkilled process. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (Yleft : NNReal → Omega → Real) (hzero : Phi 1 = 0)
    (x beta gamma : Real) (hx : 0 < x) (jumpOnly : Bool) :
    jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly = 0 := by
  classical
  have hZ := (unkilledZeroExponentForcesAllZeroV1 P Y death Phi hKilled hLaplaceLaw
    1 zero_lt_one hzero).1
  unfold jointFirstPassageMoment
  calc
    _ = ∫ _ : Omega, (0 : Real) ∂P := by
      apply integral_congr_ae
      filter_upwards [hZ] with w hw
      have hn : ¬ PassageFinite Y death x w := by
        simp [PassageFinite,strictUpcrossing,hw,not_lt_of_ge hx.le]
        intro a ha
        obtain ⟨t,ht,_⟩ := ha
        exact False.elim ht
      simp [hn]
    _ = 0 := by simp
