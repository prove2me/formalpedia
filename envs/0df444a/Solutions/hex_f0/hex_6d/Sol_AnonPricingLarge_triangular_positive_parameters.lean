-- Prove2me | solution 1 for AnonPricingLarge.triangular_positive_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:41:28.189968+00:00
-- url     : https://prove2.me/submissions/37e125af-76ee-4310-8a14-c62a58d5a862

import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular

open Filter MeasureTheory Set AnonPricingLarge QuerySampleRev
open scoped ENNReal

private lemma density_integral {a p v : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hv : p ≤ v) :
    ∫⁻ z in Ico p v, ENNReal.ofReal (a/(a+z)^2) = ENNReal.ofReal (a/(a+p)-a/(a+v)) := by
  have hc : ContinuousOn (fun z : ℝ => a/(a+z)^2) (uIcc p v) := by
    apply continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro z hz
    rw [uIcc_of_le hv] at hz
    exact pow_ne_zero _ (by change a+z ≠ 0; linarith [hz.1])
  have hi := hc.intervalIntegrable (μ:=volume)
  rw [Measure.restrict_congr_set (μ:=volume) (Ico_ae_eq_Ioc (a:=p) (b:=v)),
    ← ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall (fun _ => by positivity)),
    ← intervalIntegral.integral_of_le hv]
  congr 1
  have hd (z : ℝ) (hz : z ∈ uIcc p v) :
      HasDerivAt (fun y => -a/(a+y)) (a/(a+z)^2) z := by
    rw [uIcc_of_le hv] at hz
    convert (hasDerivAt_const z (-a)).div ((hasDerivAt_id z).const_add a) (by dsimp; linarith [hz.1]) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring

private lemma tail {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) (p : ℝ) (hp : 0 ≤ p) :
    triLaw r q (Ici p) = if p ≤ r/q then ENNReal.ofReal ((r/(1-q))/(r/(1-q)+p)) else 0 := by
  let a := r/(1-q)
  let v := r/q
  have ha : 0 < a := div_pos hr (sub_pos.mpr hq1)
  have hv : 0 < v := div_pos hr hq
  have hatom : a/(a+v)=q := by
    apply (div_eq_iff (by linarith : a+v ≠ 0)).2
    dsimp [a,v]; field_simp [hq.ne', ne_of_gt (sub_pos.mpr hq1)]; ring
  simp only [triLaw,if_neg hq.ne',Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.dirac_apply' _ measurableSet_Ici]
  change (∫⁻ z in Ici p ∩ Ico 0 v, ENNReal.ofReal (a/(a+z)^2)) +
    ENNReal.ofReal q * (Ici p).indicator 1 v = _
  split_ifs with h
  · have H : Ici p ∩ Ico 0 v = Ico p v := by ext z; simp; grind
    rw [H,density_integral ha hp h,hatom,indicator_of_mem (show v ∈ Ici p from h)]
    simp only [Pi.one_apply,mul_one]
    have hqle : q ≤ a/(a+p) := by rw [← hatom]; gcongr
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hqle) hq.le]; congr 1; ring
  · have H : Ici p ∩ Ico 0 v = ∅ := by ext z; simp; grind
    rw [H,indicator_of_notMem (show v ∉ Ici p from h)]; simp

private lemma supported {r q : ℝ} (hr : 0 < r) (hq : 0 < q) : IsValueLaw (triLaw r q) := by
  have hv := div_pos hr hq
  unfold IsValueLaw
  simp only [triLaw,if_neg hq.ne',Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Iio]
  have he : Iio (0:ℝ) ∩ Ico 0 (r/q) = ∅ := by ext z; simp; grind
  rw [he,indicator_of_notMem (show r/q ∉ Iio 0 from not_lt.mpr hv.le)]; simp

theorem solution (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) :
    IsProbabilityMeasure (triLaw r q) ∧ IsValueLaw (triLaw r q) ∧
    (∀ p : ℝ, 0 ≤ p → triLaw r q (Ici p) =
      if p ≤ r/q then ENNReal.ofReal ((r/(1-q))/(r/(1-q)+p)) else 0) ∧
    Supplement.IsQuasiRegular (triLaw r q) ∧ rStar (triLaw r q) = ENNReal.ofReal r := by
  let a := r/(1-q)
  let v := r/q
  have ha : 0 < a := div_pos hr (sub_pos.mpr hq1)
  have hv : 0 < v := div_pos hr hq
  have hatom : a/(a+v)=q := by
    apply (div_eq_iff (by linarith : a+v ≠ 0)).2
    dsimp [a,v]; field_simp [hq.ne', ne_of_gt (sub_pos.mpr hq1)]; ring
  have htail := tail hr hq hq1
  have hsup := supported hr hq
  refine ⟨⟨?_⟩,hsup,htail,?_,?_⟩
  · rw [← (Iio_union_Ici (a:=(0:ℝ))),measure_union ((by exact Set.disjoint_left.mpr (fun z hz hz' => not_lt_of_ge (show 0 ≤ z from hz') (show z < 0 from hz)) : Disjoint (Iio (0:ℝ)) (Ici 0))) measurableSet_Ici,hsup,zero_add,
      htail _ le_rfl, if_pos hv.le]
    simp [ne_of_gt ha, show r/(1-q) ≠ 0 from ha.ne']
  · intro x hx y hy hxy
    have ratio (p : ℝ) (hp : 0 < p) :
        Supplement.qregRatio (triLaw r q) p = if p ≤ v then ((a⁻¹ : ℝ) : EReal) else ⊤ := by
      unfold Supplement.qregRatio saleProb
      rw [htail _ hp.le]
      by_cases h : p ≤ v
      · rw [if_pos h, if_pos h]
        have hab : 0 < a/(a+p) := by positivity
        rw [if_neg (ne_of_gt (ENNReal.ofReal_pos.mpr hab)), ENNReal.toReal_ofReal hab.le]
        congr 1
        change ((a/(a+p))⁻¹-1)/p = a⁻¹
        field_simp
        ring
      · rw [if_neg h,if_neg h,if_pos rfl]
    by_cases h : y ≤ v
    · simp [ratio x hx,ratio y hy,h,hxy.trans h]
    · simp [ratio y hy,h]
  · apply le_antisymm
    · apply iSup_le
      intro p
      apply iSup_le
      intro hp
      unfold revenue saleProb
      rw [htail _ hp]
      split_ifs with h
      · rw [← ENNReal.ofReal_mul hp]
        apply ENNReal.ofReal_le_ofReal
        change p * (a/(a+p)) ≤ r
        rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
        dsimp [a]
        have hpr := (le_div_iff₀ hq).mp h
        field_simp [ne_of_gt (sub_pos.mpr hq1)]
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq1.le)
        linarith
      · simp
    · apply le_iSup_of_le v
      apply le_iSup_of_le hv.le
      unfold revenue saleProb
      rw [htail _ hv.le,if_pos le_rfl,hatom,← ENNReal.ofReal_mul hv.le]
      simp [v, hq.ne']
