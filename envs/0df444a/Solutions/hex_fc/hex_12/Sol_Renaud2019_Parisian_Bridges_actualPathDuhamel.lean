-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualPathDuhamel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:21:19.818725+00:00
-- url     : https://prove2.me/submissions/5242d1c4-05a7-46d2-aeb5-14853cd49ea0

import Theorems.hex_7e.hex_4f.Thm_Renaud2019_Parisian_Bridges_shiftedKilledPathPayoff
import Theorems.hex_40.hex_3c.Thm_Renaud2019_Parisian_Bridges_pathOccupationDuhamel
import Theorems.hex_3a.hex_5a.Thm_Renaud2019_Parisian_Bridges_positiveTimeWindowIntegral
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q a x : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x ≤ a) (w : Ω)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hmG : Measurable G)
    (hG : ∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
      G (y,f) = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {u : ℝ | 0 < u ∧ u ≤ T.toReal ∧ y+f u.toNNReal < 0}).toReal))) :
    let T := firstUp L x a w
    G (x,fun u => L.X u w) = finiteDiscount (p+q) T +
      ENNReal.ofReal p * (∫⁻ s : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(p+q)*(s:ℝ))) *
        (if (s:ℝ≥0∞) < T ∧ 0 ≤ x+L.X s w then
          G (x+L.X s w, fun u => L.X (s+u) w - L.X s w) else 0)
          ∂positiveTimeLebesgue) := by
  classical
  dsimp only
  let T := firstUp L x a w
  let U (u : ℝ≥0) (_ : Unit) := x+L.X u w
  let A (t : ℝ) := (negativeOccupation U t.toNNReal ()).toReal
  let r := p+q
  let C (s : ℝ≥0) := G (x+L.X s w,fun u => L.X (s+u) w-L.X s w)
  let d (s : ℝ≥0) := Real.exp (-r*(s:ℝ))
  have hU : Measurable (fun u => U u ()) := measurable_const.add
    ((chat04_levy_joint_time_state_measurable L).comp (measurable_id.prodMk measurable_const))
  have hT : (⨅ (t : ℝ≥0) (_ : a < x+L.X t w), (t : ℝ≥0∞)) = T := by
    unfold T firstUp twoSidedExitUpTimeCorrected
    simp only [if_pos hx,sub_lt_iff_lt_add',add_comm x]
  have hG0 := hG x (fun u => L.X u w) (L.rightCont w)
  rw [hT] at hG0
  have hc (s : ℝ≥0) (hs : (s:ℝ≥0∞) < T) :
      C s = if T = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (-q*(T.toReal-(s:ℝ))-p*(A T.toReal-A s))) := by
    simpa only [C,T,A,U,ENNReal.toNNReal_toReal_eq,Real.toNNReal_coe] using
      Bridges.shiftedKilledPathPayoff L p q a x hx w s G hG hs
  change _ = finiteDiscount r T + ENNReal.ofReal p *
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (d s) *
      (if (s:ℝ≥0∞) < T ∧ 0 ≤ U s () then C s else 0) ∂positiveTimeLebesgue)
  by_cases hInf : T = ⊤
  · rw [hG0,if_pos hInf,finiteDiscount,if_pos hInf]
    have hI : (∫⁻ s : ℝ≥0, ENNReal.ofReal (d s) *
        (if (s:ℝ≥0∞) < T ∧ 0 ≤ U s () then C s else 0) ∂positiveTimeLebesgue) = 0 := by
      trans (∫⁻ _ : ℝ≥0, 0 ∂positiveTimeLebesgue)
      · apply lintegral_congr
        intro s
        split_ifs with hs
        · rw [hc s hs.1,if_pos hInf,mul_zero]
        · rw [mul_zero]
      · simp
    rw [hI,mul_zero,add_zero]
  · let t := T.toNNReal
    have ht : (t:ℝ≥0∞) = T := ENNReal.coe_toNNReal hInf
    have htR : (t:ℝ) = T.toReal := ENNReal.coe_toNNReal_eq_toReal T
    let f (s : ℝ≥0) := p*d s*(if 0 ≤ U s () then (C s).toReal else 0)
    have hX : Measurable (fun s : ℝ≥0 => L.X s w) :=
      (chat04_levy_joint_time_state_measurable L).comp (measurable_id.prodMk measurable_const)
    have hCm : Measurable C := hmG.comp (hU.prodMk (measurable_pi_lambda _ (fun u =>
      (hX.comp (measurable_id.add_const u)).sub hX)))
    have hd : Measurable d := (measurable_const.mul measurable_subtype_coe).exp
    have hf : Measurable f := (measurable_const.mul hd).mul
      (Measurable.ite (measurableSet_le measurable_const hU) hCm.ennreal_toReal measurable_const)
    have hfn (s : ℝ≥0) : 0 ≤ f s := by unfold f; split <;> positivity
    have hfB (s : ℝ≥0) (hs : s<t) : f s ≤ p := by
      have hs' : (s:ℝ≥0∞) < T := by rw [← ht]; exact ENNReal.coe_lt_coe.mpr hs
      have hδ : d s ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg hp hq)) s.coe_nonneg)
      have hAt : A s ≤ A T.toReal := by
        unfold A negativeOccupation
        have hμ : volume {u : ℝ | 0 < u ∧ u ≤ (T.toNNReal:ℝ) ∧ U u.toNNReal () < 0} ≠ ⊤ :=
          ne_of_lt ((measure_mono (show {u : ℝ | 0 < u ∧ u ≤ (T.toNNReal:ℝ) ∧ U u.toNNReal () < 0} ⊆
            Icc 0 T.toReal from fun u hu => ⟨hu.1.le,by simpa only [ENNReal.coe_toNNReal_eq_toReal] using hu.2.1⟩)).trans_lt
            isCompact_Icc.measure_lt_top)
        rw [Real.toNNReal_coe,ENNReal.toNNReal_toReal_eq]
        exact ENNReal.toReal_mono hμ (measure_mono (fun u hu => ⟨hu.1,hu.2.1.trans
          (NNReal.coe_le_coe.mpr hs.le),hu.2.2⟩))
      have hc1 : (C s).toReal ≤ 1 := by
        rw [hc s hs',if_neg hInf,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        apply Real.exp_le_one_iff.mpr
        exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
          (sub_nonneg.mpr (htR ▸ NNReal.coe_le_coe.mpr hs.le))).trans (mul_nonneg hp (sub_nonneg.mpr hAt)))
      unfold f
      split
      · have hh : p*d s ≤ p := by simpa using mul_le_mul_of_nonneg_left hδ hp
        exact (mul_le_mul_of_nonneg_left hc1 (mul_nonneg hp (show 0 ≤ d s from Real.exp_nonneg _))).trans (by simpa only [mul_one] using hh)
      · rw [mul_zero]; exact hp
    have hfi : IntegrableOn (fun s : ℝ => f s.toNNReal) (Ioo (0:ℝ) (t:ℝ)) := by
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0:ℝ) (t:ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact
          (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
      apply Integrable.of_mem_Icc (0:ℝ) p (hf.comp measurable_real_toNNReal).aemeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      refine ⟨hfn _, hfB _ ?_⟩
      exact NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal _ hs.1.le] using hs.2)
    have hwin := Bridges.positiveTimeWindowIntegral t f hf hfi hfn
    have hI : ENNReal.ofReal p * (∫⁻ s : ℝ≥0, ENNReal.ofReal (d s) *
        (if (s:ℝ≥0∞) < T ∧ 0 ≤ U s () then C s else 0) ∂positiveTimeLebesgue) =
        ENNReal.ofReal (∫ s in (0:ℝ)..(t:ℝ), f s.toNNReal) := by
      rw [← hwin, ← lintegral_const_mul]
      · apply lintegral_congr
        intro s
        by_cases hs : s<t
        · have hs' : (s:ℝ≥0∞) < T := ht ▸ ENNReal.coe_lt_coe.mpr hs
          by_cases hU' : 0 ≤ U s ()
          · have hCfin : C s ≠ ⊤ := by rw [hc s hs',if_neg hInf]; exact ENNReal.ofReal_ne_top
            have hpd : 0 ≤ p*d s := mul_nonneg hp (Real.exp_nonneg _)
            have hd0 : 0 ≤ d s := Real.exp_nonneg _
            simp only [f,hs,hs',hU',true_and,if_true,ENNReal.ofReal_mul hpd,
              ENNReal.ofReal_mul hp,ENNReal.ofReal_mul hd0,ENNReal.ofReal_toReal hCfin,mul_assoc]
          · simp [f,hs,hU']
        · have hs' : ¬ (s:ℝ≥0∞) < T := fun h => hs (ENNReal.coe_lt_coe.mp (ht.symm ▸ h))
          simp [hs,hs']
      · exact hd.ennreal_ofReal.mul (Measurable.ite
          ((measurableSet_lt ENNReal.continuous_coe.measurable measurable_const).inter
            (measurableSet_le measurable_const hU)) hCm measurable_const)
    have hF : (∫ s in (0:ℝ)..(t:ℝ), f s.toNNReal) =
       ∫ s in (0:ℝ)..(t:ℝ), p*(if 0 ≤ U s.toNNReal () then 1 else 0) *
        Real.exp (-(p+q)*s-q*((t:ℝ)-s)-p*(A t-A s)) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,intervalIntegral.integral_of_le t.coe_nonneg,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hs' : (s.toNNReal:ℝ≥0∞) < T := by
        rw [← ht]
        exact ENNReal.coe_lt_coe.mpr
          (NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal _ hs.1.le] using hs.2))
      have hcoe : (s.toNNReal:ℝ) = s := Real.coe_toNNReal _ hs.1.le
      dsimp only [f,d,r]
      rw [hc s.toNNReal hs',if_neg hInf,ENNReal.toReal_ofReal (Real.exp_nonneg _),
        hcoe,← htR]
      by_cases h : 0 ≤ U s.toNNReal ()
      · simp only [h,if_true,mul_one,mul_assoc,← Real.exp_add]
        congr 2
        ring
      · simp [h]
    have hD := Bridges.pathOccupationDuhamel U () hU p q (t:ℝ) hp t.coe_nonneg
    change Real.exp (-q*(t:ℝ)-p*A t) = _ at hD
    rw [hI,hG0,if_neg hInf,finiteDiscount,if_neg hInf,hF]
    have Hvol : (volume {u : ℝ | 0 < u ∧ u ≤ T.toReal ∧ x+L.X u.toNNReal w < 0}).toReal = A T.toReal := by
      simp only [A,negativeOccupation,ENNReal.toNNReal_toReal_eq,ENNReal.coe_toNNReal_eq_toReal,U]
    rw [Hvol]
    have hnI : 0 ≤ ∫ s in (0:ℝ)..(t:ℝ), f s.toNNReal :=
      intervalIntegral.integral_nonneg t.coe_nonneg (fun s _ => hfn _)
    rw [hF] at hnI
    rw [← htR]
    have hD' : Real.exp (-q*(t:ℝ)-p*A t) = Real.exp (-r*(t:ℝ)) +
        ∫ s in (0:ℝ)..(t:ℝ), p*(if 0 ≤ U s.toNNReal () then 1 else 0) *
          Real.exp (-(p+q)*s-q*((t:ℝ)-s)-p*(A t-A s)) := by
      simpa only [r,add_comm q p] using hD
    rw [hD',ENNReal.ofReal_add (Real.exp_nonneg _) hnI]
