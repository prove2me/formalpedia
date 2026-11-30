-- Prove2me | solution 1 for Kyprianou.Ch05.positiveWeightedPassageSpatialIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:13:40.731825+00:00
-- url     : https://prove2.me/submissions/3902e6f4-cbc8-477d-a93b-6c2d1d7e0694

import Theorems.hex_b6.hex_81.Thm_Kyprianou_Ch05_twoMarkWeightedPassageLIntegralV1
import Theorems.hex_32.hex_22.Thm_Kyprianou_Ch05_jointFirstPassageMomentUnitBoundV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Exponentially weighted jump moments are integrable over positive barriers. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q beta gamma : Real) (hq : 0 < q) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) :
    IntegrableOn (fun x => Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x true) (Ioi 0) := by
  classical
  letI : SigmaFinite Pi := (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  letI : SigmaFinite (U 0) := potentialSigmaFiniteOfFiniteLaplaceV1 (U 0) (by
    have h := killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled hTriplet
      (by simpa only [sub_zero] using hLaplaceLaw) U hPotential 0 le_rfl 1 zero_le_one
    rw [show (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂(U 0)) =
      (ENNReal.ofReal (Phi 1))⁻¹ by simpa using h]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr h1))
  let F : Real × Real × Real → ENNReal := fun p =>
    if 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 < p.2.1+p.2.2 then
      ENNReal.ofReal (Real.exp (-q*p.1-beta*p.2.1-gamma*(p.2.1+p.2.2-p.1))) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
          (measurableSet_lt measurable_fst
            ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    · fun_prop
    · exact measurable_const
  let g : Real → ENNReal := fun x => ∫⁻ p, F (x,p) ∂(U 0).prod Pi
  let f : Real → Real := fun x => Real.exp (-q*x)*
    jointFirstPassageMoment P Y Yleft death beta gamma x true
  have hG : Measurable g := hF.lintegral_prod_right'
  have hB (x : Real) (hx : 0 < x) :=
    jointFirstPassageMomentUnitBoundV1 P Y Yleft death hKilled hLeft x beta gamma hx hb hg true
  have hEq : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Ioi (0 : Real))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [show ENNReal.ofReal (f x) = _ from
      twoMarkWeightedPassageLIntegralV1 P Y Yleft death d Pi Phi U hKilled hTriplet
        hLaplaceLaw hLeft hPotential x q beta gamma hx hb hg
        (unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw h1 x)]
    symm
    exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hf : AEMeasurable f (volume.restrict (Ioi (0 : Real))) :=
    hG.ennreal_toReal.aemeasurable.congr (by
      filter_upwards [hEq,ae_restrict_mem (μ := volume) measurableSet_Ioi] with x he hx
      rw [← he,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hB x hx).1)])
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  change ‖f x‖ ≤ Real.exp (-q*x)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hB x hx).1)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hB x hx).2
