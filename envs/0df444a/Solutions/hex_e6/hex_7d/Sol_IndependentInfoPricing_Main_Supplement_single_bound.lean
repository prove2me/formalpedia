-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.single_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:53.953905+00:00
-- url     : https://prove2.me/submissions/67e8a493-a0c1-4650-b849-169135e88aaf

import Definitions.hex_90.hex_f6.Def_IndependentInfoPricing_Main_Supplement_TwoItem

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

private lemma optimal_interval (hD : MagnitudeScope D f) :
    ∃ q : ℝ, monopolyPrice D ≤ q ∧ 0 < survival D q ∧
      ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q := by
  obtain ⟨q, hq, he, hmax⟩ := optimum hD
  have hq' : monopolyPrice D ≤ q := by
    apply csInf_le (show BddBelow {p : ℝ | 0 ≤ p ∧ scalarRevenue D = ENNReal.ofReal p * D (Set.Ici p)}
      from ⟨0, fun _ hp => hp.1⟩)
    exact ⟨hq, he.trans (revenue_enn hD hq)⟩
  obtain ⟨l, _, hl0, _, hls⟩ := support_left hD
  have h0 : 0 < survival D 0 := by linarith [tail_anti hD hl0]
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < survival D x :=
    ((survival_calculus hD).1.continuousAt.continuousWithinAt.tendsto).eventually (Ioi_mem_nhds h0)
  obtain ⟨x, hs, hx⟩ := (hevent.and self_mem_nhdsWithin).exists
  have hx' : 0 < x := hx
  exact ⟨q, hq', pos_of_mul_pos_right ((mul_pos hx' hs).trans_le (hmax x hx'.le)) hq, hmax⟩

private lemma eta_support (hD : MagnitudeScope D f) {s : ℝ} (he : 0 < eta D f s) :
    s ∈ lawSupport D ∧ 0 ≤ s := by
  have h : s ∈ lawSupport D := by
    by_contra hn
    have hni : s ∉ interior (lawSupport D) := fun h => hn (interior_subset h)
    simp [eta, hni, hn] at he
  obtain ⟨l, _, hl0, hlo, _⟩ := support_left hD
  exact ⟨h, hl0.trans (hlo s h)⟩

private lemma point_real (hD : MagnitudeScope D f) {x : ℝ} (hx : 0 ≤ x)
    (hi : x ∈ interior (lawSupport D)) (hs : 0 < survival D x) :
    pointEta D f x = ENNReal.ofReal (x / (x + reverseVirtual D f x)) := by
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 x hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  have he : pointEta D f x ≠ ∞ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (ENNReal.toReal_pos_iff.mp hs).1.ne'
  rw [← ENNReal.ofReal_toReal he]
  congr 1
  rw [pointEta, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    reverseVirtual, virtualValue, ← survival, show x + -(x - survival D x / (f x).toReal) =
    survival D x / (f x).toReal by ring, div_div_eq_mul_div]

private lemma sign_up_to (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t q : ℝ} (hti : t ∈ interior (lawSupport D)) (ht : 0 < t) (htq : t ≤ q)
    (hq : q ∈ lawSupport D) (hmax : ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q) :
    0 ≤ reverseVirtual D f t := by
  rcases htq.eq_or_lt with heq | hlt
  · subst q
    have hm : IsLocalMax (revenueCurve D) t :=
      (show IsMaxOn (revenueCurve D) (Set.Ici 0) t from fun y hy => hmax y hy).isLocalMax
        (Ici_mem_nhds ht)
    have hd : HasDerivAt (revenueCurve D) (1 * survival D t + t * (-(f t).toReal)) t :=
      (hasDerivAt_id' t).mul ((survival_calculus hD).2 t hti)
    obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 t hti
    have hf := ENNReal.toReal_pos hpos.ne' hfin
    rw [reverseVirtual, virtualValue, neg_nonneg, sub_nonpos, le_div_iff₀ hf]
    linarith [hm.hasDerivAt_eq_zero hd]
  exact good_sign hD hreg hti hq hlt (hmax t ht.le)

private lemma eta_compare (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s t : ℝ} (hsi : s ∈ lawSupport D) (hs : 0 ≤ s) (hst : s < t)
    (hti : t ∈ interior (lawSupport D)) (hSt : 0 < survival D t)
    (hc : 0 ≤ reverseVirtual D f t) (hden : 0 < s + reverseVirtual D f t) :
    eta D f s ≤ ENNReal.ofReal (s / (s + reverseVirtual D f t)) := by
  have cmp (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) (hi : x ∈ interior (lawSupport D))
      (hdenx : 0 < x + reverseVirtual D f t) :
      pointEta D f x ≤ ENNReal.ofReal (x / (x + reverseVirtual D f t)) := by
    rw [point_real hD hx hi (hSt.trans_le (tail_anti hD hxt))]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hx hdenx
      (add_le_add_right (neg_le_neg (hreg hi hti hxt)) _))
  rw [eta]
  split_ifs with hi h
  · exact cmp s hs hst.le hi hden
  · have hc' : ContinuousAt (fun x => x / (x + reverseVirtual D f t)) s :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) hden.ne'
    have htend : Tendsto (fun x => ENNReal.ofReal (x / (x + reverseVirtual D f t))) (𝓝[>] s)
        (𝓝 (ENNReal.ofReal (s / (s + reverseVirtual D f t)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc'.continuousWithinAt.tendsto
    refine le_trans (liminf_le_liminf ?_) htend.liminf_eq.le
    filter_upwards [Ioo_mem_nhdsGT hst] with x hx
    exact cmp x (hs.trans hx.1.le) hx.2.le (inside_between hD hsi (interior_subset hti) hx)
      (add_pos_of_pos_of_nonneg (hs.trans_lt hx.1) hc)
  · exact bot_le

private lemma virtual_bound (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s t : ℝ} (hst : s < t) {q : ℝ} (ht : t ≤ q) (hsq : 0 < survival D q)
    (hmax : ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q) (he : 0 < eta D f s)
    (hfin : eta D f s ≠ ∞) :
    t ∈ interior (lawSupport D) ∧ 0 < survival D t ∧ 0 ≤ reverseVirtual D f t ∧
    reverseVirtual D f t ≤ s * ((1 - etaReal D f s) / etaReal D f s) := by
  obtain ⟨hsi, hs⟩ := eta_support hD he
  have hst' := hsq.trans_le (tail_anti hD ht)
  have hti := inside_tail hD hsi hst hst'
  have hqi := inside_tail hD hsi (hst.trans_le ht) hsq
  have hc := sign_up_to hD hreg hti (hs.trans_lt hst) ht (interior_subset hqi) hmax
  refine ⟨hti, hst', hc, ?_⟩
  have hpos : 0 < etaReal D f s := ENNReal.toReal_pos he.ne' hfin
  rcases (add_nonneg hs hc).eq_or_lt with heq | hden
  · have hs0 : s = 0 := by linarith
    rw [hs0, zero_mul]
    linarith
  have hb : etaReal D f s ≤ s / (s + reverseVirtual D f t) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hs hden.le)
      (eta_compare hD hreg hsi hs hst hti hst' hc hden)
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  linarith [(le_div_iff₀ hden).mp hb]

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

private lemma cap_compare (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s q d : ℝ} (hs : 0 < s) (hsq : s ≤ q) (hsup : s ∈ lawSupport D)
    (hq : 0 < survival D q) (hmax : ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q)
    (hd : 0 ≤ d) (hb : ∀ t ∈ Set.Ioo s q, reverseVirtual D f t ≤ s*d)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg' : ∀ x, s < x → g x = s * d * survival D x / x) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (cappedRevenue D y) ≤ ENNReal.ofReal (revenueCurve D s) +
      ∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y := by
  have hcont : Continuous (revenueCurve D) := continuous_id.mul (survival_calculus hD).1
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hy) hcont.continuousOn
  have hcap : cappedRevenue D y ≤ revenueCurve D p := by
    refine csSup_le ⟨_, p, hp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hpm hz
  rcases hsq.eq_or_lt with he | hlt
  · subst q
    exact le_add_right (ENNReal.ofReal_le_ofReal (hcap.trans (hmax p hp.1)))
  have hqi := inside_tail hD hsup hlt hq
  rcases le_or_gt p s with hps | hps
  · suffices h : revenueCurve D p ≤ revenueCurve D s from
      le_add_right (ENNReal.ofReal_le_ofReal (hcap.trans h))
    obtain ⟨l, hl, _, hlo, hls⟩ := support_left hD
    rcases (hlo s hsup).eq_or_lt with heq | hi
    · rw [revenueCurve, revenueCurve, ← heq, hls, mul_one]
      exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans (heq ▸ hps)
    have hsi := inside_tail hD hl hi (hq.trans_le (tail_anti hD hsq))
    have hc := good_sign hD hreg hsi (interior_subset hqi) hlt (hmax s hs.le)
    have hline := global_line hD hreg hsi hs.le hc hp.1
    unfold revenueCurve
    linarith [mul_le_mul_of_nonneg_left (tail_anti hD hps) hc]
  let z := min p q
  have hsz : s < z := lt_min hps hlt
  have hzq : z ≤ q := min_le_right _ _
  have hzy : z ≤ y := (min_le_left _ _).trans hp.2
  have hpz : revenueCurve D p ≤ revenueCurve D z := by
    rcases le_total p q with h | h
    · simp [z, min_eq_left h]
    · simpa [z, min_eq_right h] using hmax p hp.1
  have hcmp : revenueCurve D z ≤ revenueCurve D s + ∫ x in s..z, g x := by
    let G := fun u => ∫ x in s..u, g x
    have hG : Continuous G := intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) s
    have hder (x : ℝ) (hx : x ∈ Set.Ioo s z) : HasDerivAt (fun u => revenueCurve D u - G u)
        (1 * survival D x + x * (-(f x).toReal) - g x) x := by
      have hi := inside_between hD hsup (interior_subset hqi) (show x ∈ Set.Ioo s q from
        ⟨hx.1, hx.2.trans_le hzq⟩)
      exact ((hasDerivAt_id' x).mul ((survival_calculus hD).2 x hi)).sub
        (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s x)
          hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ _ hsz (hcont.sub hG).continuousOn hder
    have hxq := hx.2.trans_le hzq
    have hxi := inside_between hD hsup (interior_subset hqi) (show x ∈ Set.Ioo s q from ⟨hx.1,hxq⟩)
    have hx0 := hs.trans hx.1
    obtain ⟨hf, hfp⟩ := hD.2.1.2.2.2.2.1 x hxi
    have hfx := ENNReal.toReal_pos hfp.ne' hf
    have hc := good_sign hD hreg hxi (interior_subset hqi) hxq (hmax x hx0.le)
    have ident : survival D x - x * (f x).toReal = reverseVirtual D f x * (f x).toReal := by
      rw [reverseVirtual, virtualValue]
      field_simp
      ring
    have hle : survival D x - x * (f x).toReal ≤ g x := by
      rw [hg' x hx.1, ident]
      refine le_trans (mul_le_mul_of_nonneg_right (hb x ⟨hx.1, hxq⟩) hfx.le) ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hx0).mpr (by
        linarith [mul_nonneg hc hfx.le])) (mul_nonneg hs.le hd)
    have hdiff := (eq_div_iff (sub_pos.mpr hsz).ne').mp he
    simp only [Pi.sub_apply] at hdiff
    have hgs : G s = 0 := intervalIntegral.integral_same
    change revenueCurve D z ≤ revenueCurve D s + G z
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hsz.le)]
  refine le_trans (ENNReal.ofReal_le_ofReal (hcap.trans (hpz.trans hcmp))) ?_
  have hnn : 0 ≤ revenueCurve D s := mul_nonneg hs.le ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add hnn (intervalIntegral.integral_nonneg hsz.le (fun x _ => hg0 x)),
    intervalIntegral.integral_of_le hsz.le, ofReal_integral_eq_lintegral_ofReal
      ((hg.intervalIntegrable s z).1) (Filter.Eventually.of_forall hg0)]
  apply add_le_add_right
  refine le_trans ?_ (lintegral_mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc s z ⊆ Set.Ioi s))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact le_of_eq (Set.indicator_of_mem (show y ∈ Set.Ici x from hx.2.trans hzy) (fun _ => ENNReal.ofReal (g x))).symm

private lemma integral_bound {E : Measure ℝ} [IsProbabilityMeasure D] [IsProbabilityMeasure E]
    {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) {R : ℝ≥0∞}
    (hr : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) ≤ R)
    {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ x, s < x → g x = s*d*survival D x / x) :
    (∫⁻ y, ∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y ∂volume ∂E) ≤
      R * ENNReal.ofReal d := by
  have hmeas : Measurable (Function.uncurry (fun y x : ℝ =>
      (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y)) := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ENNReal.ofReal (g p.2) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hg.measurable.comp measurable_snd).ennreal_ofReal measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hrpow : (∫⁻ x in Set.Ioi s, ENNReal.ofReal (x ^ (-2 : ℝ))) = ENNReal.ofReal (s⁻¹) := by
    have h2 : (-2 : ℝ) < -1 := by norm_num
    have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi s)] (fun x => x ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (hs.trans hx).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h2 hs) hn,
      integral_Ioi_rpow_of_lt h2 hs]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ ∫⁻ x in Set.Ioi s, (R * ENNReal.ofReal (s*d)) * ENNReal.ofReal (x ^ (-2 : ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 := hs.trans hx
      rw [lintegral_indicator_const measurableSet_Ici, hg' x hx]
      calc
        _ = (ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) * ENNReal.ofReal (s*d)) *
            ENNReal.ofReal (x ^ (-2 : ℝ)) := by
          have hId : s*d*survival D x / x = x * survival D x * (s*d) * x ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hx0.le, Real.rpow_two]
            field_simp
          have hnn : 0 ≤ survival D x := ENNReal.toReal_nonneg
          rw [hId, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hx0.le hnn)
            (mul_nonneg hs.le hd)), ENNReal.ofReal_mul (mul_nonneg hx0.le hnn),
            ENNReal.ofReal_mul hx0.le, survival, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          ac_rfl
        _ ≤ _ := by gcongr; exact hr x hx0.le
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), hrpow, mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hs.le hd), show s*d*s⁻¹ = d by field_simp]

private lemma single_side {E : Measure ℝ} {e : ℝ → ℝ≥0∞} (hD : MagnitudeScope D f)
    (hE : MagnitudeScope E e) (hreg : Regular D f) {R : ℝ≥0∞}
    (hr : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) ≤ R)
    (s : ℝ) (hsq : s ≤ monopolyPrice D) (he : 0 < eta D f s) (hlt : eta D f s < 1) :
    relValue D E ≤ ENNReal.ofReal (revenueCurve D s) +
      R * ENNReal.ofReal ((1 - etaReal D f s) / etaReal D f s) := by
  have := hD.2.1.1
  have := hE.2.1.1
  let d := (1 - etaReal D f s) / etaReal D f s
  have hfin := (hlt.trans ENNReal.one_lt_top).ne
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by
    rw [etaReal, ← ENNReal.toReal_one, ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top]
    exact hlt.le)) ENNReal.toReal_nonneg
  obtain ⟨q, hq, hsq', hmax⟩ := optimal_interval hD
  obtain ⟨hsup, hs⟩ := eta_support hD he
  have hb (t : ℝ) (ht : t ∈ Set.Ioo s q) : reverseVirtual D f t ≤ s*d :=
    (virtual_bound hD hreg ht.1 ht.2.le hsq' hmax he hfin).2.2.2
  have hspos : 0 < s := by
    rcases hs.eq_or_lt with h | h
    · by_contra hn
      obtain ⟨l, _, hl0, _, hls⟩ := support_left hD
      have h0 : 0 < survival D 0 := by linarith [tail_anti hD hl0]
      have hE' : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < survival D x :=
        ((survival_calculus hD).1.continuousAt.continuousWithinAt.tendsto).eventually (Ioi_mem_nhds h0)
      obtain ⟨x, hx1, hx2⟩ := (hE'.and self_mem_nhdsWithin).exists
      have hx0 : 0 < x := hx2
      have hq0 : 0 < q * survival D q := (mul_pos hx0 hx1).trans_le (hmax x hx0.le)
      have hsq0 : s < q := h ▸ pos_of_mul_pos_left hq0 hsq'.le
      have hqi := inside_tail hD hsup hsq0 hsq'
      obtain ⟨z, _, hsz, hzq, hz⟩ := adjusted_slope hD hsup (interior_subset hqi) hsq0 0
      have hc : -virtualValue D f z ≤ 0 := by
        change reverseVirtual D f z ≤ 0
        exact (hb z ⟨hsz, hzq⟩).trans (by rw [← h, zero_mul])
      have hle := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hsq0.le)
        (show 0 ≤ (f z).toReal from ENNReal.toReal_nonneg)) hc
      rw [← h] at hz hle
      simp only [add_zero, zero_mul, sub_zero] at hz hle
      exact (not_le.mpr hq0) (hz.le.trans hle)
    exact h
  let g (x : ℝ) := s*d*survival D x / max x s
  have hg : Continuous g := (continuous_const.mul (survival_calculus hD).1).div
    (continuous_id.max continuous_const) (fun x => (hspos.trans_le (le_max_right x s)).ne')
  have hg0 (x : ℝ) : 0 ≤ g x := div_nonneg (mul_nonneg (mul_nonneg hs hd) ENNReal.toReal_nonneg)
    (hs.trans (le_max_right x s))
  have hg' (x : ℝ) (hx : s < x) : g x = s*d*survival D x / x := by simp [g, max_eq_left hx.le]
  have hae : ∀ᵐ y ∂E, 0 ≤ y := by simpa [ae_iff, Set.Iio] using hE.1
  calc
    relValue D E ≤ ∫⁻ y, ENNReal.ofReal (revenueCurve D s) +
        (∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y) ∂E :=
      lintegral_mono_ae (hae.mono fun _ hy => cap_compare hD hreg hspos (hsq.trans hq)
        hsup hsq' hmax hd hb hg hg0 hg' hy)
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add le_rfl (integral_bound hspos hd hr hg hg')

theorem solution (X Y : Measure ℝ) (fX fY : ℝ → ℝ≥0∞)
    (hX : MagnitudeScope X fX) (hY : MagnitudeScope Y fY)
    (hXr : Regular X fX) (hYr : Regular Y fY) :
    (∀ pX : ℝ, pX ≤ monopolyPrice X → 0 < eta X fX pX → eta X fX pX < 1 →
      relValue X Y ≤ ENNReal.ofReal (revenueCurve X pX) +
        scalarRevenue (minLaw X Y) * ENNReal.ofReal ((1 - etaReal X fX pX) / etaReal X fX pX)) ∧
    (∀ pY : ℝ, pY ≤ monopolyPrice Y → 0 < eta Y fY pY → eta Y fY pY < 1 →
      relValue Y X ≤ ENNReal.ofReal (revenueCurve Y pY) +
        scalarRevenue (minLaw X Y) * ENNReal.ofReal ((1 - etaReal Y fY pY) / etaReal Y fY pY)) := by
  have := hX.2.1.1
  have := hY.2.1.1
  have hr (p : ℝ) (hp : 0 ≤ p) : ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) ≤
      scalarRevenue (minLaw X Y) := by
    refine le_iSup_of_le p (le_iSup_of_le hp ?_)
    rw [minLaw, Measure.map_apply (by fun_prop) measurableSet_Ici,
      show (fun q : ℝ × ℝ => min q.1 q.2) ⁻¹' Set.Ici p = Set.Ici p ×ˢ Set.Ici p by
        ext q; change p ≤ min q.1 q.2 ↔ p ≤ q.1 ∧ p ≤ q.2; simp, Measure.prod_prod, mul_assoc]
  refine ⟨single_side hX hY hXr hr, single_side hY hX hYr ?_⟩
  intro p hp
  rw [mul_right_comm]
  exact hr p hp
