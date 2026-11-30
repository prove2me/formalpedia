-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledCreepingLaplaceFromJumpTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:13:31.55597+00:00
-- url     : https://prove2.me/submissions/bb3ce8cd-9ad5-4281-8134-32bb2d924990

import Theorems.hex_cd.hex_b7.Thm_Kyprianou_Ch05_positiveWeightedPassageSpatialIntegrableV1
import Theorems.hex_b6.hex_58.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAtLevelV1
import Theorems.hex_db.hex_95.Thm_Kyprianou_Ch05_jointPassageMomentZeroMarkFullV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_e9.hex_06.Thm_Kyprianou_Ch05_exercise57JumpTransformV1
import Theorems.hex_dc.hex_e1.Thm_Kyprianou_Ch05_unkilledExponentPositiveAllFromPathV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Integrated creeping probability follows from the full mass balance and the jump transform. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q : Real) (hq : 0 < q) :
    IntegrableOn (fun x => Real.exp (-q*x)*creepingProbability P Y death x) (Ioi 0) ∧
      (∫ x in Ioi (0 : Real), Real.exp (-q*x)*creepingProbability P Y death x) =
        d/Phi q := by
  have hF (x : Real) := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled
    hLaplaceLaw h1 x
  have hJ := positiveWeightedPassageSpatialIntegrableV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential h1 q 0 0 hq le_rfl le_rfl
  have hE : IntegrableOn (fun x : Real => Real.exp (-q*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
  have hEq : (fun x => Real.exp (-q*x)-
      Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death 0 0 x true) =ᵐ[
        volume.restrict (Ioi (0 : Real))] (fun x => Real.exp (-q*x)*creepingProbability P Y death x) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have h := jointPassageMomentPartitionAtLevelV1 P Y Yleft death hKilled hLeft x 0 0 hx
      le_rfl le_rfl (hF x) (Eventually.of_forall fun _ _ => by simp)
    rw [jointPassageMomentZeroMarkFullV1 P Y Yleft death x (hF x)] at h
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at h
    rw [show creepingProbability P Y death x =
      1-jointFirstPassageMoment P Y Yleft death 0 0 x true by linarith]
    ring
  refine ⟨(hE.sub hJ).congr hEq,?_⟩
  rw [← integral_congr_ae hEq,integral_sub hE hJ,integral_exp_mul_Ioi (neg_neg_of_pos hq),
    exercise57JumpTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw
      hPotential hLeft 0 0 q le_rfl le_rfl hq]
  have hzero : Phi 0 = 0 := by rw [hTriplet.2.2.2.2 0 le_rfl]; simp
  have hp := unkilledExponentPositiveAllFromPathV1 P Y death Phi hKilled
    hLaplaceLaw d Pi hTriplet h1 q hq
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,add_zero,sub_zero,hzero]
  field_simp [hq.ne',hp.ne'] <;> ring
