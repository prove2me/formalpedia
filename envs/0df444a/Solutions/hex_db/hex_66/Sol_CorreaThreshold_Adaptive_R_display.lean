-- Prove2me | solution 1 for CorreaThreshold.Adaptive.R_display
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T13:27:25.319863+00:00
-- url     : https://prove2.me/submissions/87464740-bf61-4739-aa60-aa91486e8cea

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting
import Theorems.hex_a4.hex_44.Thm_CorreaThreshold_Adaptive_quantile_sandwich

open MeasureTheory ProbabilityTheory Set Filter Topology
open CorreaThreshold.Adaptive

private lemma finv_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty := by
  have hev : ∀ᶠ x in atTop, p < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp)
  obtain ⟨x, hx⟩ := (hev.and (eventually_ge_atTop 0)).exists
  exact ⟨x, hx.2, hx.1.le⟩

private lemma finv_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ Finv μ p := by
  unfold Finv
  by_cases h : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty
  · exact le_csInf h (fun x hx => hx.1)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private lemma finv_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : 0 ≤ Finv μ p ∧ p ≤ cdf μ (Finv μ p) := by
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}
  have hne : S.Nonempty := finv_nonempty μ hp
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hnonneg : 0 ≤ Finv μ p := finv_nonneg μ p
  refine ⟨hnonneg, ?_⟩
  have hrc : ContinuousWithinAt (cdf μ) (Set.Ici (Finv μ p)) (Finv μ p) :=
    (cdf μ).right_continuous _
  have hT : Tendsto (cdf μ) (𝓝[>] (Finv μ p)) (𝓝 (cdf μ (Finv μ p))) :=
    hrc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
  exact le_trans hs.2 (monotone_cdf μ hsx.le)

private lemma finv_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p r : ℝ}
    (hpr : p ≤ r) (hr : r < 1) : Finv μ p ≤ Finv μ r := by
  apply le_csInf (finv_nonempty μ hr)
  intro x hx
  exact csInf_le ⟨0, fun y hy => hy.1⟩ ⟨hx.1, hpr.trans hx.2⟩

private lemma lt_finv_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p t : ℝ}
    (hp : p < 1) (ht : 0 ≤ t) : t < Finv μ p ↔ cdf μ t < p := by
  constructor
  · intro h
    have hnot := notMem_of_lt_csInf h ⟨0, fun x hx => hx.1⟩
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
    exact hnot ht
  · intro h
    have hle : t ≤ Finv μ p := by
      apply le_csInf (finv_nonempty μ hp)
      intro s hs
      by_contra! hst
      have := monotone_cdf μ hst.le
      linarith [hs.2]
    rcases hle.eq_or_lt with heq | hlt
    · subst t
      exact ((not_le.mpr h) (finv_mem μ hp).2).elim
    · exact hlt

private lemma finv_eq_zero_of_one_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 < p) : Finv μ p = 0 := by
  have hS : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hx⟩
    exact (not_le.mpr (lt_of_le_of_lt (cdf_le_one μ x) hp)) hx
  simp [Finv, hS]

private lemma measurable_finv (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (Finv μ) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : 0 ≤ t
  · have hset : Finv μ ⁻¹' Ioi t =
        (Ioi (cdf μ t) ∩ Iio 1) ∪ (if t < Finv μ 1 then {1} else ∅) := by
      ext p
      by_cases hp : t < Finv μ 1
      · simp only [hp, if_true]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, lt_finv_iff μ hp1 ht, hp1, hp1.ne]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, finv_eq_zero_of_one_lt μ hp1, (show ¬ p < 1 by linarith),
            hp1.ne', (not_lt_of_ge ht)]
      · simp only [hp, if_false]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, lt_finv_iff μ hp1 ht, hp1, hp1.ne]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, finv_eq_zero_of_one_lt μ hp1, (show ¬ p < 1 by linarith),
            (not_lt_of_ge ht)]
    rw [hset]
    exact (measurableSet_Ioi.inter measurableSet_Iio).union
      (by split_ifs <;> measurability)
  · have hset : Finv μ ⁻¹' Ioi t = Set.univ := by
      apply eq_univ_of_forall
      intro p
      exact (not_le.mp ht).trans_le (finv_nonneg μ p)
    rw [hset]
    exact MeasurableSet.univ

private lemma quantile_level_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Ioc 0 1) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p} =
      if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t) := by
  have ha : 1 - q < 1 := by linarith [hq.1]
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_finv μ))]
  split_ifs with h
  · have hset : {p : ℝ | t < Finv μ p} ∩ Ico (1 - q) 1 = Ico (1 - q) 1 := by
      apply inter_eq_right.mpr
      intro p hp
      exact h.trans_le (finv_mono μ hp.1 hp.2)
    rw [hset, Real.volume_Ico]
    congr 1
    ring
  · have htτ : tauQ μ q ≤ t := le_of_not_gt h
    have haF : 1 - q ≤ cdf μ t := by
      exact (finv_mem μ ha).2.trans (monotone_cdf μ htτ)
    have hset : {p : ℝ | t < Finv μ p} ∩ Ico (1 - q) 1 = Ioo (cdf μ t) 1 := by
      ext p
      by_cases hp : p < 1
      · simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ico, mem_Ioo]
        rw [lt_finv_iff μ hp ht.le]
        constructor
        · rintro ⟨hF, -, h1⟩
          exact ⟨hF, h1⟩
        · rintro ⟨hF, h1⟩
          exact ⟨hF, haF.trans hF.le, h1⟩
      · have hpnot : p ∉ Ico (1 - q) 1 := fun hmem => hp hmem.2
        simp [hpnot, hp, mem_Ioo]
    have htail : μ (Ioi t) = ENNReal.ofReal (1 - cdf μ t) := by
      have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
      rwa [measure_cdf] at hmeasure
    rw [hset, Real.volume_Ioo, htail]

private lemma Rq_eq_layercake (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    Rq μ q = ∫⁻ t in Ioi 0,
      (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p} := by
  let f : ℝ → ENNReal := Set.indicator (Ico (1 - q) 1) (fun p => ENNReal.ofReal (Finv μ p))
  have hmem (θ : ℝ) : 1 - θ ∈ Ico (1 - q) 1 ↔ θ ∈ Ioc 0 q := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hreflect := (volume.measurePreserving_sub_left (1 : ℝ)).lintegral_comp_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding f
  have hR : Rq μ q = ∫⁻ p in Ico (1 - q) 1, ENNReal.ofReal (Finv μ p) := by
    calc
      Rq μ q = ∫⁻ θ in Ioc 0 q, ENNReal.ofReal (Finv μ (1 - θ)) := rfl
      _ = ∫⁻ θ, f (1 - θ) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        apply lintegral_congr
        intro θ
        simp [f, Set.indicator_apply, hmem]
      _ = ∫⁻ p, f p := hreflect
      _ = ∫⁻ p in Ico (1 - q) 1, ENNReal.ofReal (Finv μ p) := by
        simpa only [f] using
          (lintegral_indicator (μ := volume) measurableSet_Ico
            (fun p => ENNReal.ofReal (Finv μ p)))
  rw [hR]
  exact lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall (fun p => finv_nonneg μ p))
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ico
      (fun _ hp _ hr hpr => finv_mono μ hpr hr.2))

private lemma Rq_eq_tau_add_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Ioc 0 1) :
    ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) = Rq μ q := by
  have htail (t : ℝ) : μ (Ioi t) = ENNReal.ofReal (1 - cdf μ t) := by
    have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
    rwa [measure_cdf] at hmeasure
  by_cases hzero : tauQ μ q = 0
  · simp only [hzero, ENNReal.ofReal_zero, mul_zero, zero_add]
    rw [Rq_eq_layercake]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [quantile_level_measure μ hq ht, if_neg (by
      have ht0 : 0 ≤ t := (show 0 < t from ht).le
      simpa [hzero] using not_lt_of_ge ht0), htail]
  · have hpos : 0 < tauQ μ q := lt_of_le_of_ne (finv_nonneg μ _) (Ne.symm hzero)
    rw [Rq_eq_layercake]
    have hcross : (fun t => (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p}) =ᵐ[
        volume.restrict (Ioi 0)]
        (fun t => if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact quantile_level_measure μ hq ht
    rw [lintegral_congr_ae hcross, ← Ioo_union_Ici_eq_Ioi hpos,
      lintegral_union measurableSet_Ici]
    · have hfirst : ∫⁻ t in Ioo 0 (tauQ μ q),
          (if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) =
          ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => if_pos ht.2),
          setLIntegral_const, Real.volume_Ioo, sub_zero]
      have hsecond : ∫⁻ t in Ici (tauQ μ q),
          (if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) =
          ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) := by
        rw [← Measure.restrict_congr_set (μ := volume) Ioi_ae_eq_Ici]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have htτ : tauQ μ q ≤ t := (show tauQ μ q < t from ht).le
        rw [if_neg (not_lt_of_ge htτ), htail]
      rw [hfirst, hsecond]
    · exact Set.disjoint_left.mpr (fun t ht hτ => (not_lt_of_ge hτ) ht.2)

private lemma unif01_univ : unif01 Set.univ = 1 := by
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance : IsProbabilityMeasure unif01 := ⟨unif01_univ⟩

private lemma unif01_Iic {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    unif01 (Iic s) = ENNReal.ofReal s := by
  have hset : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hus, hu0, -⟩
      exact ⟨hu0, hus⟩
    · rintro ⟨hu0, hus⟩
      exact ⟨hus, hu0, hus.trans hs1⟩
  rw [unif01, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero]

private lemma lintegral_Ioi_id (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∫⁻ x in Ioi τ, ENNReal.ofReal x ∂μ =
      μ (Ioi τ) * ENNReal.ofReal τ + ∫⁻ t in Ioi τ, μ (Ioi t) := by
  rw [lintegral_eq_lintegral_meas_lt]
  · have hcross : (fun t => (μ.restrict (Ioi τ)) {x : ℝ | t < x}) =ᵐ[
        volume.restrict (Ioi 0)] (fun t => if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmeas : MeasurableSet {x : ℝ | t < x} := measurableSet_lt measurable_const measurable_id
      rw [Measure.restrict_apply hmeas]
      split_ifs with h
      · congr 1
        apply inter_eq_right.mpr
        intro x hx
        exact h.trans_lt (show τ < x from hx)
      · congr 1
        ext x
        simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioi]
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, (not_le.mp h).trans hx⟩⟩
    rw [lintegral_congr_ae hcross, ← Ioc_union_Ioi_eq_Ioi hτ,
      lintegral_union measurableSet_Ioi]
    · have hfirst : ∫⁻ t in Ioc 0 τ, (if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) =
          μ (Ioi τ) * ENNReal.ofReal τ := by
        rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht => if_pos ht.2),
          setLIntegral_const, Real.volume_Ioc, sub_zero]
      have hsecond : ∫⁻ t in Ioi τ, (if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) =
          ∫⁻ t in Ioi τ, μ (Ioi t) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact if_neg (not_le.mpr (show τ < t from ht))
      rw [hfirst, hsecond]
    · exact Set.disjoint_left.mpr (fun t ht hτt => (not_le.mpr (show τ < t from hτt)) ht.2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hτ.trans (show τ < x from hx).le
  · exact measurable_id.aemeasurable

private lemma quantile_tie_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    μ {tauQ μ q} * unif01 (Iic (sProb μ q)) =
      ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
  let a := μ (Ioi (tauQ μ q))
  let m := μ {tauQ μ q}
  have hqs := quantile_sandwich μ hμ q hq
  have hset : ({tauQ μ q} : Set ℝ) ∪ Ioi (tauQ μ q) = Ici (tauQ μ q) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint ({tauQ μ q} : Set ℝ) (Ioi (tauQ μ q)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have heq : x = tauQ μ q := hx
    have hlt : tauQ μ q < x := hx'
    subst x
    exact (lt_irrefl _ hlt)
  have hIci : μ (Ici (tauQ μ q)) = m + a := by
    rw [← hset, measure_union hdisj measurableSet_Ioi]
  have haq : a.toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqs.2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  have hle : ENNReal.ofReal q ≤ m + a := by
    rw [← hIci]
    exact hqs.1
  have htop : m + a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hqa : q ≤ m.toReal + a.toReal := by
    have h := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_ofReal hq.1.le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  by_cases hm : m = 0
  · have hqa0 : q ≤ a.toReal := by
      simpa only [hm, ENNReal.toReal_zero, zero_add] using hqa
    have hqeq : q = a.toReal := le_antisymm hqa0 haq
    change m * unif01 (Iic (sProb μ q)) = ENNReal.ofReal (q - a.toReal)
    rw [hm, zero_mul, hqeq, sub_self, ENNReal.ofReal_zero]
  · have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm (measure_ne_top _ _)
    have hnum0 : 0 ≤ q - a.toReal := sub_nonneg.mpr haq
    have hnum : q - a.toReal ≤ m.toReal := by linarith
    have hs0 : 0 ≤ sProb μ q := by
      change 0 ≤ (q - a.toReal) / m.toReal
      exact div_nonneg hnum0 hmpos.le
    have hs1 : sProb μ q ≤ 1 := by
      change (q - a.toReal) / m.toReal ≤ 1
      exact (div_le_one hmpos).mpr hnum
    calc
      m * unif01 (Iic (sProb μ q)) = m * ENNReal.ofReal ((q - a.toReal) / m.toReal) := by
        rw [unif01_Iic hs0 hs1]
        rfl
      _ = ENNReal.ofReal m.toReal * ENNReal.ofReal ((q - a.toReal) / m.toReal) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (m.toReal * ((q - a.toReal) / m.toReal)) := by
        rw [ENNReal.ofReal_mul hmpos.le]
      _ = ENNReal.ofReal (q - a.toReal) := by
        congr 1
        field_simp [hmpos.ne']

private lemma stopQ_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    (μ.prod unif01) {p : ℝ × ℝ | stopQ μ q p.1 p.2} = ENNReal.ofReal q := by
  have hset : {p : ℝ × ℝ | stopQ μ q p.1 p.2} =
      (Ioi (tauQ μ q)) ×ˢ Set.univ ∪ ({tauQ μ q} : Set ℝ) ×ˢ Iic (sProb μ q) := by
    ext ⟨x, u⟩
    simp [stopQ]
  have hdisj : Disjoint ((Ioi (tauQ μ q)) ×ˢ (Set.univ : Set ℝ))
      (({tauQ μ q} : Set ℝ) ×ˢ Iic (sProb μ q)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x, u⟩ hx hx'
    have hlt : tauQ μ q < x := hx.1
    have heq : x = tauQ μ q := hx'.1
    subst x
    exact (lt_irrefl _ hlt)
  rw [hset, measure_union hdisj ((measurableSet_singleton _).prod measurableSet_Iic),
    Measure.prod_prod, Measure.prod_prod, unif01_univ, mul_one, quantile_tie_mass μ hμ hq]
  have haq : (μ (Ioi (tauQ μ q))).toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (quantile_sandwich μ hμ q hq).2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  calc
    μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
        ENNReal.ofReal (μ (Ioi (tauQ μ q))).toReal +
          ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
      rw [ENNReal.ofReal_toReal (measure_ne_top μ (Ioi (tauQ μ q)))]
    _ = ENNReal.ofReal ((μ (Ioi (tauQ μ q))).toReal +
          (q - (μ (Ioi (tauQ μ q))).toReal)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr haq)]
    _ = ENNReal.ofReal q := by
      congr 1
      ring

private lemma measurableSet_stopQ (μ : Measure ℝ) (q : ℝ) :
    MeasurableSet {p : ℝ × ℝ | stopQ μ q p.1 p.2} := by
  unfold stopQ
  measurability

private lemma stopQ_reward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    ∫⁻ p, Set.indicator {p : ℝ × ℝ | stopQ μ q p.1 p.2} (fun p => ENNReal.ofReal p.1) p
        ∂(μ.prod unif01) = Rq μ q := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | stopQ μ q p.1 p.2}
  have hS : MeasurableSet S := measurableSet_stopQ μ q
  have hg : Measurable (fun p : ℝ × ℝ => S.indicator (fun p => ENNReal.ofReal p.1) p) :=
    measurable_fst.ennreal_ofReal.indicator hS
  rw [lintegral_prod _ hg.aemeasurable]
  have hinner (x : ℝ) :
      ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
        if tauQ μ q < x then ENNReal.ofReal x
        else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
    by_cases hx : tauQ μ q < x
    · calc
        ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
            ∫⁻ _u, ENNReal.ofReal x ∂unif01 := by
          apply lintegral_congr
          intro u
          simp [S, stopQ, hx]
        _ = if tauQ μ q < x then ENNReal.ofReal x
            else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
          simp [hx]
    · by_cases hxτ : x = tauQ μ q
      · calc
          ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
              ∫⁻ u, (Iic (sProb μ q)).indicator (fun _ => ENNReal.ofReal x) u ∂unif01 := by
            apply lintegral_congr
            intro u
            by_cases hu : u ≤ sProb μ q <;>
              simp [S, stopQ, hxτ, hu]
          _ = ENNReal.ofReal x * unif01 (Iic (sProb μ q)) := by
            rw [lintegral_indicator measurableSet_Iic, setLIntegral_const]
          _ = if tauQ μ q < x then ENNReal.ofReal x
              else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
            simp [hxτ]
      · calc
          ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
              ∫⁻ _u, (0 : ENNReal) ∂unif01 := by
            apply lintegral_congr
            intro u
            simp [S, stopQ, hx, hxτ]
          _ = 0 := lintegral_zero
          _ = if tauQ μ q < x then ENNReal.ofReal x
              else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
            simp [hx, hxτ]
  simp_rw [hinner]
  have houter : (fun x => if tauQ μ q < x then ENNReal.ofReal x
      else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0) =
      (fun x => (Ioi (tauQ μ q)).indicator (fun x => ENNReal.ofReal x) x +
        ({tauQ μ q} : Set ℝ).indicator
          (fun _ => ENNReal.ofReal (tauQ μ q) * unif01 (Iic (sProb μ q))) x) := by
    funext x
    by_cases hx : tauQ μ q < x
    · simp [hx, ne_of_gt hx]
    · by_cases hxτ : x = tauQ μ q <;> simp [hx, hxτ]
  have hmeas1 : Measurable ((Ioi (tauQ μ q)).indicator (fun x : ℝ => ENNReal.ofReal x)) :=
    measurable_id.ennreal_ofReal.indicator measurableSet_Ioi
  rw [houter, lintegral_add_left hmeas1,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator (measurableSet_singleton _),
    setLIntegral_const, lintegral_Ioi_id μ (τ := tauQ μ q) (finv_nonneg μ _)]
  have htie := quantile_tie_mass μ hμ hq
  have haq : (μ (Ioi (tauQ μ q))).toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (quantile_sandwich μ hμ q hq).2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  have hsum : μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
      ENNReal.ofReal q := by
    calc
      μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
          ENNReal.ofReal (μ (Ioi (tauQ μ q))).toReal +
            ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top μ (Ioi (tauQ μ q)))]
      _ = ENNReal.ofReal ((μ (Ioi (tauQ μ q))).toReal +
            (q - (μ (Ioi (tauQ μ q))).toReal)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr haq)]
      _ = ENNReal.ofReal q := by
        congr 1
        ring
  calc
    μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * unif01 (Iic (sProb μ q)) * μ {tauQ μ q} =
      μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * (μ {tauQ μ q} * unif01 (Iic (sProb μ q))) := by ring
    _ = μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
      rw [htie]
    _ = (μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal)) *
        ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) := by ring
    _ = ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), μ (Ioi t) := by rw [hsum]
    _ = ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) := by
      apply congrArg (ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) + ·)
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
      rwa [measure_cdf] at hmeasure
    _ = Rq μ q := Rq_eq_tau_add_tail μ hq

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (q : ℝ) (hq : q ∈ Set.Ioc 0 1) :
    (μ.prod unif01) {p : ℝ × ℝ | stopQ μ q p.1 p.2} = ENNReal.ofReal q ∧
      ∫⁻ p, Set.indicator {p : ℝ × ℝ | stopQ μ q p.1 p.2} (fun p => ENNReal.ofReal p.1) p
          ∂(μ.prod unif01) = Rq μ q ∧
      ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
          ∫⁻ t in Set.Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) = Rq μ q := by
  exact ⟨stopQ_measure μ hμ hq, stopQ_reward μ hμ hq, Rq_eq_tau_add_tail μ hq⟩
