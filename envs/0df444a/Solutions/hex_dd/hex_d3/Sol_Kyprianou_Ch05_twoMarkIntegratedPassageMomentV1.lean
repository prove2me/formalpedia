-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkIntegratedPassageMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:29:42.576513+00:00
-- url     : https://prove2.me/submissions/42dbda9f-74e3-40a9-af0a-2c7948dc4f5c

import Theorems.hex_b6.hex_81.Thm_Kyprianou_Ch05_twoMarkWeightedPassageLIntegralV1
import Theorems.hex_90.hex_c1.Thm_Kyprianou_Ch05_twoMarkCrossingTonelliV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The spatially integrated jump moment factors into the potential and Levy deficit transforms. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    [SigmaFinite Pi] [SigmaFinite (U 0)]
    (hU : ∀ᵐ v ∂(U 0), 0 ≤ v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (q beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (hq : gamma < q)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ((∫⁻ v, ENNReal.ofReal (Real.exp (-(q+beta)*v)) ∂(U 0)) *
        (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi)).toReal := by
  classical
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
  have hN (x : Real) : 0 ≤ f x := by
    apply mul_nonneg (Real.exp_pos _).le
    unfold jointFirstPassageMoment
    apply integral_nonneg
    intro w
    change 0 ≤ (if PassageFinite Y death x w ∧
      (true = false ∨ 0 < passageOvershoot Y death x w) then
      Real.exp (-beta*Yleft (passageFiniteTime Y death x w) w-
        gamma*passageOvershoot Y death x w) else 0)
    split <;> positivity
  have hEq : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Ioi (0 : Real))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [show ENNReal.ofReal (f x) = _ from
      twoMarkWeightedPassageLIntegralV1 P Y Yleft death d Pi Phi U hKilled hTriplet
        hLaplaceLaw hLeft hPotential x q beta gamma hx hb hg (hfin x hx)]
    symm
    exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hf : AEMeasurable f (volume.restrict (Ioi (0 : Real))) :=
    hG.ennreal_toReal.aemeasurable.congr (by
      filter_upwards [hEq] with x hx
      rw [← hx,ENNReal.toReal_ofReal (hN x)])
  change (∫ x in Ioi (0 : Real), f x) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hN) hf.aestronglyMeasurable,
    lintegral_congr_ae hEq]
  have he (x : Real) : g x = ∫⁻ v, ∫⁻ z, F (x,v,z) ∂Pi ∂(U 0) :=
    lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [he]
  rw [twoMarkCrossingTonelliV1 (U 0) Pi hU hPi q beta gamma hq]
