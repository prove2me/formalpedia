-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.capped_revenue_properties
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:52.855171+00:00
-- url     : https://prove2.me/submissions/54027d3a-7419-4297-a88d-bc80c7ab7259

import Definitions.hex_a3.hex_e2.Def_IndependentInfoPricing_Main_Supplement_Regularity

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
open Topology Filter

variable {D : Measure ℝ} {f : ℝ → ℝ≥0∞}

private lemma support_eq (D : Measure ℝ) : lawSupport D = D.support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hsub
    exact (hx r hr).trans_le (measure_mono hsub)
  · intro hx r hr
    exact hx _ (Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r))

private lemma support_left (hD : MagnitudeScope D f) :
    ∃ l : ℝ, l ∈ lawSupport D ∧ 0 ≤ l ∧ (∀ x ∈ lawSupport D, l ≤ x) ∧ survival D l = 1 := by
  have := hD.2.1.1
  rw [support_eq]
  have hlo : (0 : ℝ) ∈ lowerBounds D.support := by
    intro x hx
    by_contra! h
    exact ((Measure.mem_support_iff_forall x).mp hx _ (Iio_mem_nhds h)).ne' hD.1
  have hne := Measure.nonempty_support (μ := D) (by intro h; simpa [h] using measure_univ (μ := D))
  have hb : BddBelow D.support := ⟨0, hlo⟩
  have hl := Measure.isClosed_support.csInf_mem hne hb
  refine ⟨_, hl, hlo hl, fun _ hx => csInf_le hb hx, ?_⟩
  have hp : D (Set.Ici (sInf D.support)) = 1 := by
    apply (prob_compl_eq_zero_iff measurableSet_Ici).mp
    exact measure_mono_null (Set.compl_subset_compl.mpr (fun _ hx => csInf_le hb hx))
      Measure.measure_compl_support
  rw [survival, hp, ENNReal.toReal_one]

private lemma inside_between (hD : MagnitudeScope D f) {x y z : ℝ}
    (hx : x ∈ lawSupport D) (hy : y ∈ lawSupport D) (hz : z ∈ Set.Ioo x y) :
    z ∈ interior (lawSupport D) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2)
    (hD.2.1.2.2.2.1.out hx hy))

private lemma inside_tail (hD : MagnitudeScope D f) {l x : ℝ} (hl : l ∈ lawSupport D)
    (hlx : l < x) (hx : 0 < survival D x) : x ∈ interior (lawSupport D) := by
  have : NullSingletonClass D := by rw [hD.2.1.2.2.1]; infer_instance
  have hp := (ENNReal.toReal_pos_iff.mp hx).1
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := D))] at hp
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ (Measure.measure_compl_support (μ := D))
  intro y hy hys
  rw [← support_eq] at hys
  exact hn (inside_between hD hl hys ⟨hlx, hy⟩)

private lemma tail_anti (hD : MagnitudeScope D f) : Antitone (survival D) := by
  have := hD.2.1.1
  exact fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr h)

private lemma survival_calculus (hD : MagnitudeScope D f) :
    Continuous (survival D) ∧ ∀ x ∈ interior (lawSupport D),
      HasDerivAt (survival D) (-(f x).toReal) x := by
  have := hD.2.1.1
  obtain ⟨_, hm, he, _, _, hc⟩ := hD.2.1
  let g := fun t => (f t).toReal
  have hfin : (∫⁻ x, f x) ≠ ∞ := by
    have h : D Set.univ = 1 := measure_univ
    rw [he, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at h
    exact h ▸ ENNReal.one_ne_top
  have hg : Integrable g := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have tail (x : ℝ) : survival D x = ∫ t in Set.Ioi x, g t := by
    rw [← integral_Ici_eq_integral_Ioi, survival, he, withDensity_apply f measurableSet_Ici]
    exact (integral_toReal hm.aemeasurable (ae_restrict_of_ae (ae_lt_top hm hfin))).symm
  have diff (a b : ℝ) (hab : a ≤ b) : survival D a = (∫ t in a..b, g t) + survival D b := by
    rw [tail, tail, intervalIntegral.integral_of_le hab, ← setIntegral_union _ measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hab]
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy
  have form : survival D = fun x => survival D 0 - ∫ t in (0 : ℝ)..x, g t := by
    funext x
    rcases le_total 0 x with h | h
    · linarith [diff 0 x h]
    · rw [intervalIntegral.integral_symm]
      linarith [diff x 0 h]
  rw [form]
  refine ⟨continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) _), ?_⟩
  intro x hx
  have hcx : ContinuousAt g x := hc.continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable
    hm.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hcx).const_sub _

private lemma revenue_enn (hD : MagnitudeScope D f) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (revenueCurve D p) = ENNReal.ofReal p * D (Set.Ici p) := by
  have := hD.2.1.1
  rw [revenueCurve, survival, ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (measure_ne_top D _)]

private lemma optimum (hD : MagnitudeScope D f) :
    ∃ q : ℝ, 0 ≤ q ∧ scalarRevenue D = ENNReal.ofReal (revenueCurve D q) ∧
      ∀ p : ℝ, 0 ≤ p → revenueCurve D p ≤ revenueCurve D q := by
  obtain ⟨q, hq, he⟩ := hD.2.2
  rw [← revenue_enn hD hq] at he
  refine ⟨q, hq, he, fun p hp => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)).mp
  rw [← he, revenue_enn hD hp]
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma adjusted_slope (hD : MagnitudeScope D f) {a b : ℝ}
    (ha : a ∈ lawSupport D) (hb : b ∈ lawSupport D) (hab : a < b) (c : ℝ) :
    ∃ z ∈ interior (lawSupport D), a < z ∧ z < b ∧
    (b + c) * survival D b - (a + c) * survival D a =
      (b - a) * (f z).toReal * (-virtualValue D f z - c) := by
  obtain ⟨hc, hd⟩ := survival_calculus hD
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => (x + c) * survival D x) (fun x => 1 * survival D x + (x+c) * (-(f x).toReal))
    hab ((continuous_id.add continuous_const).mul hc).continuousOn
    (fun x hx => ((hasDerivAt_id' x).add_const c).mul (hd x (inside_between hD ha hb hx)))
  have hi := inside_between hD ha hb hz
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨z, hi, hz.1, hz.2, ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, virtualValue]
  field_simp
  ring

private lemma support_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t p : ℝ} (ht : t ∈ interior (lawSupport D)) (hp : p ∈ lawSupport D) :
    (p + reverseVirtual D f t) * survival D p ≤ (t + reverseVirtual D f t) * survival D t := by
  rcases lt_trichotomy p t with h | rfl | h
  · obtain ⟨z, hz, _, hzt, he⟩ := adjusted_slope hD hp (interior_subset ht) h (reverseVirtual D f t)
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonneg.mpr (neg_le_neg (hreg hz ht hzt.le)))
  · exact le_rfl
  · obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset ht) hp h (reverseVirtual D f t)
    apply sub_nonpos.mp
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonpos.mpr (neg_le_neg (hreg ht hz htz.le)))

private lemma below_one (hD : MagnitudeScope D f) (x : ℝ) : survival D x ≤ 1 := by
  have := hD.2.1.1
  exact measureReal_le_one

private lemma good_sign (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t q : ℝ} (hti : t ∈ interior (lawSupport D)) (hqi : q ∈ lawSupport D)
    (htq : t < q) (hrev : revenueCurve D t ≤ revenueCurve D q) :
    0 ≤ reverseVirtual D f t := by
  obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset hti) hqi htq 0
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hz
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  simp only [add_zero, sub_zero] at he
  rw [reverseVirtual]
  apply le_trans _ (neg_le_neg (hreg hti hz htz.le))
  apply nonneg_of_mul_nonneg_right _ (mul_pos (sub_pos.mpr htq) hf)
  rw [← he]
  exact sub_nonneg.mpr hrev

private lemma global_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (hti : t ∈ interior (lawSupport D)) (ht : 0 ≤ t)
    (hc : 0 ≤ reverseVirtual D f t) {y : ℝ} (hy : 0 ≤ y) :
    (y + reverseVirtual D f t) * survival D y ≤ (t + reverseVirtual D f t) * survival D t := by
  obtain ⟨l, hl, _, _, hls⟩ := support_left hD
  rcases le_or_gt y l with h | h
  · apply le_trans _ (support_line hD hreg hti hl)
    rw [hls, mul_one]
    exact (mul_le_of_le_one_right (add_nonneg hy hc) (below_one hD y)).trans (by linarith)
  rcases (show 0 ≤ survival D y from ENNReal.toReal_nonneg).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact mul_nonneg (add_nonneg ht hc) ENNReal.toReal_nonneg
  exact support_line hD hreg hti (interior_subset (inside_tail hD hl h he))

private lemma has_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ p ∈ Set.Icc (0 : ℝ) t, ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D p + m * (y - t) := by
  obtain ⟨q, hq, _, hmax⟩ := optimum hD
  by_cases h : ∃ p ∈ Set.Icc (0 : ℝ) t, revenueCurve D q ≤ revenueCurve D p
  · obtain ⟨p, hp, hu⟩ := h
    refine ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, fun y hy => ?_⟩
    simpa using (hmax y hy).trans hu
  have htq : t < q := lt_of_not_ge fun e => h ⟨q, ⟨hq, e⟩, le_rfl⟩
  have hq0 : 0 < revenueCurve D q := by
    by_contra! he
    exact h ⟨0, ⟨le_rfl, ht⟩, by simpa [revenueCurve] using he⟩
  obtain ⟨l, hl, hl0, _, hls⟩ := support_left hD
  refine ⟨t, ⟨ht, le_rfl⟩, ?_⟩
  rcases le_or_gt t l with ht' | ht'
  · have ht1 : survival D t = 1 := le_antisymm (below_one hD t) (hls ▸ tail_anti hD ht')
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun y hy => ?_⟩
    rw [revenueCurve, revenueCurve, ht1]
    linarith [mul_le_of_le_one_right hy (below_one hD y)]
  have hsq : 0 < survival D q := pos_of_mul_pos_right hq0 hq
  have hti := inside_tail hD hl ht' (hsq.trans_le (tail_anti hD htq.le))
  have hqi := inside_tail hD hl (ht'.trans htq) hsq
  let c := reverseVirtual D f t
  have hc : 0 ≤ c := good_sign hD hreg hti (interior_subset hqi) htq (hmax t ht)
  have ht0 := hl0.trans_lt ht'
  have hs : 0 ≤ survival D t := ENNReal.toReal_nonneg
  have htc := add_pos_of_pos_of_nonneg ht0 hc
  refine ⟨c * survival D t / (t + c), ⟨by positivity, (div_le_one htc).mpr ?_⟩, ?_⟩
  · linarith [mul_le_of_le_one_right hc (below_one hD t)]
  intro y hy
  have line : (y + c) * survival D y ≤ (t + c) * survival D t := global_line hD hreg hti ht hc hy
  rw [revenueCurve, revenueCurve]
  field_simp
  by_cases hy0 : y = 0
  · subst y
    nlinarith [mul_nonneg (sq_nonneg t) hs]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hy (Ne.symm hy0)) hc)
  nlinarith only [mul_le_mul_of_nonneg_left line (mul_nonneg hy htc.le),
    mul_nonneg (mul_nonneg hc hs) (sq_nonneg (y - t))]

private lemma cap_bounds (hD : MagnitudeScope D f) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (revenueCurve D '' Set.Icc 0 t) := by
  refine ⟨t, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2

private lemma capped_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) : ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → cappedRevenue D y ≤ cappedRevenue D t + m * (y - t) := by
  obtain ⟨p, hp, m, hm, he⟩ := has_plane hD hreg ht
  have hpt : revenueCurve D p ≤ cappedRevenue D t := le_csSup (cap_bounds hD ht) ⟨p, hp, rfl⟩
  refine ⟨m, hm, fun y hy => csSup_le ⟨_, 0, ⟨le_rfl, hy⟩, rfl⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (he z hz.1).trans (add_le_add hpt (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hz.2 t) hm.1))

theorem solution (D : Measure ℝ) (hD : RegularMagnitude D) :
    MonotoneOn (cappedRevenue D) (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) (cappedRevenue D) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (cappedRevenue D) a b) ∧
    cappedRevenue D 0 = 0 ∧
    ∀ z : ℝ, 0 ≤ z → 0 ≤ cappedRevenue D z ∧ cappedRevenue D z ≤ z := by
  obtain ⟨f, hD, hreg⟩ := hD
  have bounds (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cappedRevenue D t ∧ cappedRevenue D t ≤ t := by
    constructor
    · have h : revenueCurve D 0 ≤ cappedRevenue D t :=
        le_csSup (cap_bounds hD ht) ⟨0, ⟨le_rfl, ht⟩, rfl⟩
      simpa [revenueCurve] using h
    · refine csSup_le ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2
  have hm : MonotoneOn (cappedRevenue D) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact csSup_le_csSup (cap_bounds hD hy) ⟨_, 0, ⟨le_rfl, hx⟩, rfl⟩
      (Set.image_mono (Set.Icc_subset_Icc_right hxy))
  refine ⟨hm, ⟨convex_Ici _, ?_⟩, ?_, le_antisymm (bounds 0 le_rfl).2 (bounds 0 le_rfl).1, bounds⟩
  · intro x hx y hy a b ha hb hab
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    let t := a*x+b*y
    have ht : 0 ≤ t := by unfold t; positivity
    obtain ⟨m, _, he⟩ := capped_plane hD hreg ht
    change _ ≤ cappedRevenue D t
    calc
      _ ≤ a * (cappedRevenue D t + m * (x-t)) + b * (cappedRevenue D t + m * (y-t)) :=
        add_le_add (mul_le_mul_of_nonneg_left (he x hx) ha) (mul_le_mul_of_nonneg_left (he y hy) hb)
      _ = cappedRevenue D t := by
        have eq : a*x+b*y=t := rfl
        linear_combination (cappedRevenue D t - m*t) * hab + m * eq
  · intro a b ha hab
    have hl : LipschitzOnWith 1 (cappedRevenue D) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      have hx' := ha.trans hx.1
      have hy' := ha.trans hy.1
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      wlog h : y ≤ x generalizing x y
      · rw [abs_sub_comm, abs_sub_comm x y]
        exact this y hy x hx hy' hx' (le_of_not_ge h)
      rw [abs_of_nonneg (sub_nonneg.mpr (hm hy' hx' h)), abs_of_nonneg (sub_nonneg.mpr h)]
      obtain ⟨m, hmem, he⟩ := capped_plane hD hreg hy'
      linarith [he x hx', mul_le_of_le_one_left (sub_nonneg.mpr h) hmem.2]
    exact hl.absolutelyContinuousOnInterval
