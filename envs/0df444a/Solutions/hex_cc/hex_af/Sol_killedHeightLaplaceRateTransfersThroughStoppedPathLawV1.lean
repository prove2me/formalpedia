-- Prove2me | solution 1 for killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:38:38.789445+00:00
-- url     : https://prove2.me/submissions/c54a578e-0d7f-416e-b4ae-2ee45b2b7c67

import Mathlib
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_89.hex_31.Thm_Kyprianou_Ch05_killedPotential_aliveLaplace_lintegral
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (H : NNReal → Ω → NNReal) (H' : NNReal → Ω' → NNReal)
    (D : Ω → WithTop NNReal) (D' : Ω' → WithTop NNReal)
    (η d : ℝ) (Pi : Measure ℝ) (Φ κ : ℝ → ℝ)
    (hKill : IsKilledSubordinator P' (fun t w => (H' t w : ℝ)) D' η)
    (hTrip : IsKilledLaplaceTriplet η d Pi Φ)
    (hLap : ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, Real.exp (-q * (H' t w : ℝ)) ∂P') = Real.exp (-(t : ℝ) * (Φ q-η)))
    (hκ : ∀ q : ℝ, 0 ≤ q →
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q * (H 1 w : ℝ)) else 0 ∂P) =
        Real.exp (-κ q)) :
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
    Measurable K → Measurable K' → P.map K = P'.map K' →
      ∀ q : ℝ, 0 ≤ q → κ q = Φ q := by
  classical
  dsimp only
  intro hm hm' hMap q hq
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let F (z : W) : ENNReal := if ((1 : NNReal) : WithTop NNReal) < z.1 then
    ENNReal.ofReal (Real.exp (-q * ((z.2 1).untopD 0 : NNReal))) else 0
  let f (z : W) : ℝ := if ((1 : NNReal) : WithTop NNReal) < z.1 then
    Real.exp (-q * ((z.2 1).untopD 0 : NNReal)) else 0
  have hf : Measurable f := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    apply Real.continuous_exp.measurable.comp
    exact measurable_const.mul (NNReal.continuous_coe.measurable.comp
      ((WithTop.measurable_untopD 0).comp ((measurable_pi_apply 1).comp measurable_snd)))
  have hF : Measurable F := by
    convert ENNReal.measurable_ofReal.comp hf using 1
    ext z
    change F z = ENNReal.ofReal (f z)
    unfold F f
    split_ifs <;> simp
  have hmain :
      (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) =
      (∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P') := by
    have ha := lintegral_map (μ := P) hF hm
    have hb := lintegral_map (μ := P') hF hm'
    rw [hMap,hb] at ha
    have hP : (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then
        ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) =
        ∫⁻ w : Ω, F (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
          (H t w : WithTop NNReal) else ⊤) ∂P := by
      apply lintegral_congr
      intro w
      by_cases hw : ((1 : NNReal) : WithTop NNReal) < D w <;>
        simp only [F,hw,if_true,if_false,WithTop.untopD_coe]
    have hQ : (∫⁻ w : Ω', F (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
          (H' t w : WithTop NNReal) else ⊤) ∂P') =
        ∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then
        ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P' := by
      apply lintegral_congr
      intro w
      by_cases hw : ((1 : NNReal) : WithTop NNReal) < D' w <;>
        simp only [F,hw,if_true,if_false,WithTop.untopD_coe]
    exact hP.trans (ha.symm.trans hQ)
  have hs : MeasurableSet {w : Ω' | ((1 : NNReal) : WithTop NNReal) < D' w} :=
    measurableSet_lt measurable_const hm'.fst
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P' (fun t w => (H' t w : ℝ)) D' η hKill
  have hCalc : (∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then
      ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P') =
      ENNReal.ofReal (Real.exp (-Φ q)) := by
    rw [show (fun w : Ω' => if ((1 : NNReal) : WithTop NNReal) < D' w then
        ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0) =
      {w : Ω' | ((1 : NNReal) : WithTop NNReal) < D' w}.indicator (fun w => ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ)))) from by
        funext w
        simp only [Set.indicator_apply, Set.mem_ofPred_eq],
      lintegral_indicator hs]
    simpa using killedPotential_aliveLaplace_lintegral P' (fun t w => (H' t w : ℝ)) D' η d Pi Φ
      hKill hTrip hLap U hU 1 (by norm_num) q hq
  have hm0 : Measurable (fun w : Ω => if ((1 : NNReal) : WithTop NNReal) < D w then
      Real.exp (-q * (H 1 w : ℝ)) else 0) := by
    convert hf.comp hm using 1
    ext w
    by_cases hw : ((1 : NNReal) : WithTop NNReal) < D w <;>
      simp only [Function.comp_apply,f,hw,if_true,if_false,WithTop.untopD_coe]
  have hl := hκ q hq
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (by intro w; split <;> positivity)) hm0.aestronglyMeasurable] at hl
  have hv :
      (∫⁻ w : Ω, ENNReal.ofReal (if ((1 : NNReal) : WithTop NNReal) < D w then
          Real.exp (-q * (H 1 w : ℝ)) else 0) ∂P) =
      (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) := by
    apply lintegral_congr
    intro w
    split_ifs <;> simp
  rw [hv,hmain,hCalc,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hl
  exact neg_inj.mp (Real.exp_injective hl.symm)

