-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:55:02.275697+00:00
-- url     : https://prove2.me/submissions/2f58bdd7-47e1-43aa-a8f1-53f35679e05a

import Theorems.hex_96.hex_ad.Thm_Kyprianou_Ch05_passageWeightedOccupationLowerIntegralV1
import Theorems.hex_82.hex_e9.Thm_Kyprianou_Ch05_passageWeightedOccupationJointVersionsV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) =
      ∫ r in Ioi (0 : Real), (fun s : NNReal => (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P)) r.toNNReal ∂volume  := by
  classical
  obtain ⟨F,G,hF,hG,hFn,hGn,hFG⟩ :=
    passageWeightedOccupationJointVersionsV1 P Y death eta hKilled alpha beta x hx
  let g : ℝ → Omega → ℝ := fun r w => if PassageFinite Y death x w ∧
      ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : WithTop NNReal) < death w
    then Real.exp (-alpha * ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : ℝ)
      - beta * Y (passageFiniteTime Y death x w + r.toNNReal) w) else 0
  have hEq (r : ℝ) : (fun w => G (r,w)) =ᵐ[P] g r := by
    filter_upwards [hFG] with w hw
    exact (hw r).2
  have hGi (r : ℝ) : Integrable (fun w => G (r,w)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hFG,hKilled.1.2] with w hw hm
    rw [Real.norm_eq_abs, abs_of_nonneg (hGn (r,w)),(hw r).2]
    split_ifs
    · apply Real.exp_le_one_iff.mpr
      have hy : 0 ≤ Y (passageFiniteTime Y death x w + r.toNNReal) w := by
        rw [← congrFun hKilled.1.1.start_zero w]
        exact hm bot_le
      exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha) (NNReal.coe_nonneg _)).trans (mul_nonneg hb hy))
    · exact zero_le_one
  have hInt (r : ℝ) : (∫ w, G (r,w) ∂P) = ∫ w, g r w ∂P :=
    integral_congr_ae (hEq r)
  have hEnn (r : ℝ) : ENNReal.ofReal (∫ w, G (r,w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (G (r,w)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hGi r) (ae_of_all _ fun w => hGn (r,w))
  have hm : Measurable (fun r => ∫ w, G (r,w) ∂P) := by
    have hh : (fun r => ∫ w, G (r,w) ∂P) =
        fun r => (∫⁻ w, ENNReal.ofReal (G (r,w)) ∂P).toReal := by
      funext r
      rw [← hEnn r, ENNReal.toReal_ofReal (integral_nonneg fun w => hGn (r,w))]
    rw [hh]
    exact hG.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
  calc
    _ = (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-beta*z)) ∂(U alpha)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => Real.exp_nonneg _)
        (by fun_prop)
    _ = (∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, ENNReal.ofReal (G (r,w)) ∂P ∂volume).toReal := by
      congr 1
      rw [passageWeightedOccupationLowerIntegralV1 P Y death eta d Pi Phi hKilled
        hTriplet hLaplaceLaw alpha beta x ha hb hx U hPotential hc]
      apply lintegral_congr
      intro r
      apply lintegral_congr_ae
      filter_upwards [hEq r] with w hw
      exact congrArg ENNReal.ofReal hw.symm
    _ = ∫ r in Ioi (0 : ℝ), ∫ w, G (r,w) ∂P ∂volume := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun r => integral_nonneg fun w => hGn (r,w)) hm.aestronglyMeasurable]
      simp_rw [hEnn]
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ hInt
