-- Prove2me | solution 1 for JLPot.reg_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:09.781864+00:00
-- url     : https://prove2.me/submissions/0bd7ce3d-f143-4752-ac13-0930e9581216

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace RBAux
open JLPot

variable {n : ℕ}

noncomputable abbrev PB (μ : Fin (n + 1) → Measure (ℝ × ℝ)) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun k => (μ k).map Prod.snd

abbrev Sbox (j : Fin (n + 1)) (S : Set ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.univ.pi (fun k => if k = j then Set.univ else S)

abbrev Good (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (j : Fin (n + 1)) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧
    ∀ a, (p.1 - a) * winProb μ sel j a ≤ (p.1 - p.2) * winProb μ sel j p.2

instance mapSnd_prob (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin (n + 1)) : IsProbabilityMeasure ((μ k).map Prod.snd) :=
  Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

section basic
variable (μ : Fin (n + 1) → Measure (ℝ × ℝ))

lemma lowBid_nonneg : 0 ≤ lowBid μ := le_max_left _ _

lemma bidCDF_nonneg (k : Fin (n + 1)) (t : ℝ) : 0 ≤ bidCDF μ k t := ENNReal.toReal_nonneg

lemma bidCDFlt_nonneg (k : Fin (n + 1)) (t : ℝ) : 0 ≤ bidCDFlt μ k t := ENNReal.toReal_nonneg

lemma compCDF_nonneg (k : Fin (n + 1)) (t : ℝ) : 0 ≤ compCDF μ k t :=
  Finset.prod_nonneg (fun i _ => bidCDF_nonneg μ i t)

lemma compCDFlt_nonneg (k : Fin (n + 1)) (t : ℝ) : 0 ≤ compCDFlt μ k t :=
  Finset.prod_nonneg (fun i _ => bidCDFlt_nonneg μ i t)

variable [∀ k, IsProbabilityMeasure (μ k)]

lemma bidCDF_le_one (k : Fin (n + 1)) (t : ℝ) : bidCDF μ k t ≤ 1 := by
  unfold bidCDF
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma bidCDF_mono (k : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t) : bidCDF μ k s ≤ bidCDF μ k t := by
  unfold bidCDF
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp => le_trans hp hst))

lemma bidCDF_le_lt (k : Fin (n + 1)) {s t : ℝ} (hst : s < t) : bidCDF μ k s ≤ bidCDFlt μ k t := by
  unfold bidCDF bidCDFlt
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp => lt_of_le_of_lt hp hst))

lemma compCDF_le_one (k : Fin (n + 1)) (t : ℝ) : compCDF μ k t ≤ 1 :=
  Finset.prod_le_one (fun i _ => bidCDF_nonneg μ i t) (fun i _ => bidCDF_le_one μ i t)

lemma compCDF_mono (k : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t) : compCDF μ k s ≤ compCDF μ k t :=
  Finset.prod_le_prod (fun i _ => bidCDF_nonneg μ i s) (fun i _ => bidCDF_mono μ i hst)

lemma comp_le_lt (k : Fin (n + 1)) {s t : ℝ} (hst : s < t) : compCDF μ k s ≤ compCDFlt μ k t :=
  Finset.prod_le_prod (fun i _ => bidCDF_nonneg μ i s) (fun i _ => bidCDF_le_lt μ i hst)

lemma sbox_meas (j : Fin (n + 1)) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (Sbox j S) :=
  MeasurableSet.univ_pi (fun k => by split_ifs; exacts [MeasurableSet.univ, hS])

lemma int_box (j : Fin (n + 1)) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫ bs, (Sbox j S).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs ∂(PB μ)
      = ∏ k ∈ Finset.univ.erase j, (μ k {p : ℝ × ℝ | p.2 ∈ S}).toReal := by
  rw [integral_indicator_one (sbox_meas j hS), measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  beta_reduce
  rw [if_pos rfl, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hk), Measure.map_apply measurable_snd hS]
  rfl

end basic

section sel
variable {μ : Fin (n + 1) → Measure (ℝ × ℝ)} {sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {V : ℝ}

lemma sel_le_one (h : FPEq μ sel V) (b : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : sel b j ≤ 1 := by
  have := Finset.single_le_sum (f := fun k => sel b k) (fun k _ => h.sel_nonneg b k)
    (Finset.mem_univ j)
  simpa [h.sel_sum b] using this

lemma sel_eq_zero (h : FPEq μ sel V) (b : Fin (n + 1) → ℝ) (j k : Fin (n + 1))
    (hk : b j < b k) : sel b j = 0 := by
  by_contra hne
  have := h.sel_highest b j (lt_of_le_of_ne (h.sel_nonneg b j) (Ne.symm hne)) k
  linarith

lemma sel_eq_one (h : FPEq μ sel V) (b : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hj : ∀ k, k ≠ j → b k < b j) : sel b j = 1 := by
  have hs := h.sel_sum b
  rw [Finset.sum_eq_single j (fun k _ hk => sel_eq_zero h b k j (hj k hk)) (by simp)] at hs
  exact hs

lemma win_integrable (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) :
    Integrable (fun bs => sel (Function.update bs j a) j) (PB μ) := by
  have := h.prob
  refine Integrable.of_bound ((h.sel_meas j).comp measurable_update_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun bs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.sel_nonneg _ _)]
  exact sel_le_one h _ _

lemma win_eq (h : FPEq μ sel V) (j : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) :
    winProb μ sel j a = ∫ bs, sel (Function.update bs j a) j ∂(PB μ) := by
  unfold winProb; rw [if_pos ha]

lemma pt_le (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) (bs : Fin (n + 1) → ℝ) :
    sel (Function.update bs j a) j ≤ (Sbox j (Set.Iic a)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs := by
  by_cases hbs : bs ∈ Sbox j (Set.Iic a)
  · rw [Set.indicator_of_mem hbs, Pi.one_apply]; exact sel_le_one h _ _
  · rw [Set.indicator_of_notMem hbs]
    simp only [Sbox, Set.mem_univ_pi, not_forall] at hbs
    obtain ⟨k, hk⟩ := hbs
    by_cases hkj : k = j
    · subst hkj; simp at hk
    · rw [if_neg hkj, Set.mem_Iic, not_le] at hk
      apply le_of_eq
      apply sel_eq_zero h _ j k
      rw [Function.update_self, Function.update_of_ne hkj]; exact hk

lemma pt_ge (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) (bs : Fin (n + 1) → ℝ) :
    (Sbox j (Set.Iio a)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs ≤ sel (Function.update bs j a) j := by
  by_cases hbs : bs ∈ Sbox j (Set.Iio a)
  · rw [Set.indicator_of_mem hbs, Pi.one_apply]
    apply le_of_eq; symm
    apply sel_eq_one h _ j
    intro k hkj
    simp only [Sbox, Set.mem_univ_pi] at hbs
    have := hbs k
    rw [if_neg hkj] at this
    rw [Function.update_self, Function.update_of_ne hkj]; exact this
  · rw [Set.indicator_of_notMem hbs]; exact h.sel_nonneg _ _

lemma ind_integrable (j : Fin (n + 1)) {S : Set ℝ} (hS : MeasurableSet S) [∀ k, IsProbabilityMeasure (μ k)] :
    Integrable ((Sbox j S).indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) (PB μ) :=
  (integrable_const (1 : ℝ)).indicator (sbox_meas j hS)

lemma win_le (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) :
    winProb μ sel j a ≤ compCDF μ j a := by
  have := h.prob
  by_cases ha : 0 ≤ a
  · rw [win_eq h j ha]
    have hc : ∫ bs, (Sbox j (Set.Iic a)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs ∂(PB μ)
        = compCDF μ j a := int_box μ j _ measurableSet_Iic
    rw [← hc]
    exact integral_mono (win_integrable h j a) (ind_integrable j measurableSet_Iic)
      (fun bs => pt_le h j a bs)
  · unfold winProb; rw [if_neg ha]; exact compCDF_nonneg μ j a

lemma win_ge (h : FPEq μ sel V) (j : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) :
    compCDFlt μ j a ≤ winProb μ sel j a := by
  have := h.prob
  rw [win_eq h j ha]
  have hc : ∫ bs, (Sbox j (Set.Iio a)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs ∂(PB μ)
      = compCDFlt μ j a := int_box μ j _ measurableSet_Iio
  rw [← hc]
  exact integral_mono (ind_integrable j measurableSet_Iio) (win_integrable h j a)
    (fun bs => pt_ge h j a bs)

lemma win_nonneg (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) : 0 ≤ winProb μ sel j a := by
  unfold winProb
  split_ifs
  · exact integral_nonneg (fun bs => h.sel_nonneg _ _)
  · exact le_refl _

lemma win_le_one (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) : winProb μ sel j a ≤ 1 := by
  have := h.prob
  exact (win_le h j a).trans (compCDF_le_one μ j a)

lemma win_mono (h : FPEq μ sel V) (j : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t) :
    winProb μ sel j s ≤ winProb μ sel j t := by
  have := h.prob
  rcases hst.lt_or_eq with hlt | heq
  · by_cases hs : 0 ≤ s
    · calc winProb μ sel j s ≤ compCDF μ j s := win_le h j s
        _ ≤ compCDFlt μ j t := comp_le_lt μ j hlt
        _ ≤ winProb μ sel j t := win_ge h j (hs.trans hlt.le)
    · have : winProb μ sel j s = 0 := by unfold winProb; rw [if_neg hs]
      rw [this]; exact win_nonneg h j t
  · rw [heq]

lemma top_pos (h : FPEq μ sel V) (t : ℝ) (ht : lowBid μ < t) : 0 < topCDF μ t := by
  have := h.prob
  have hmono : ∀ s t : ℝ, s ≤ t → topCDF μ s ≤ topCDF μ t := fun s t hst =>
    Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k s) (fun k _ => bidCDF_mono μ k hst)
  have hne : ∃ s, 0 < topCDF μ s := by
    have : ∀ k, ∀ᶠ x in Filter.atTop, 0 < bidCDF μ k x := by
      intro k
      have ht := tendsto_measure_Iic_atTop ((μ k).map Prod.snd)
      rw [measure_univ] at ht
      filter_upwards [ht.eventually (lt_mem_nhds (zero_lt_one : (0 : ENNReal) < 1))] with x hx
      unfold bidCDF
      rw [Measure.map_apply measurable_snd measurableSet_Iic] at hx
      exact ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
    obtain ⟨x, hx⟩ := (Filter.eventually_all.2 this).exists
    exact ⟨x, Finset.prod_pos (fun k _ => hx k)⟩
  obtain ⟨s, hs, hst⟩ : ∃ s, 0 < topCDF μ s ∧ s < t := by
    unfold lowBid at ht
    by_cases hb : BddBelow {t : ℝ | 0 < topCDF μ t}
    · obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (le_max_right _ _) ht)
      exact ⟨s, hs, hst⟩
    · rw [not_bddBelow_iff] at hb
      obtain ⟨s, hs, hst⟩ := hb t
      exact ⟨s, hs, hst⟩
  exact lt_of_lt_of_le hs (hmono s t hst.le)

lemma bid_pos (h : FPEq μ sel V) (k : Fin (n + 1)) {t : ℝ} (ht : lowBid μ < t) :
    0 < bidCDF μ k t := by
  have hp := top_pos h t ht
  unfold topCDF at hp
  have hne := (Finset.prod_ne_zero_iff.mp hp.ne') k (Finset.mem_univ k)
  exact lt_of_le_of_ne (bidCDF_nonneg μ k t) (Ne.symm hne)

lemma comp_pos (h : FPEq μ sel V) (k : Fin (n + 1)) {t : ℝ} (ht : lowBid μ < t) :
    0 < compCDF μ k t :=
  Finset.prod_pos (fun i _ => bid_pos h i ht)

lemma complt_pos (h : FPEq μ sel V) (k : Fin (n + 1)) {t : ℝ} (ht : lowBid μ < t) :
    0 < compCDFlt μ k t := by
  have := h.prob
  have h1 : lowBid μ < (lowBid μ + t) / 2 := by linarith
  have h2 : (lowBid μ + t) / 2 < t := by linarith
  exact lt_of_lt_of_le (comp_pos h k h1) (comp_le_lt μ k h2)

lemma exists_good (h : FPEq μ sel V) (j : Fin (n + 1)) {s : Set (ℝ × ℝ)} (hs : μ j s ≠ 0) :
    ∃ p ∈ s, Good μ sel V j p := by
  by_contra hcon
  push Not at hcon
  apply hs
  exact measure_mono_null (fun p hp => hcon p hp) (ae_iff.mp (h.good j))

/-- S1: a good type bidding above the bottom level has value strictly above its bid. -/
lemma s1 (h : FPEq μ sel V) {j : Fin (n + 1)} {p : ℝ × ℝ} (hp : Good μ sel V j p)
    (hb : lowBid μ < p.2) : p.2 < p.1 := by
  have hs1 : lowBid μ < (lowBid μ + p.2) / 2 := by linarith
  have hs2 : (lowBid μ + p.2) / 2 < p.2 := by linarith
  have hs0 : 0 ≤ (lowBid μ + p.2) / 2 := (lowBid_nonneg μ).trans hs1.le
  have hW : 0 < winProb μ sel j ((lowBid μ + p.2) / 2) :=
    lt_of_lt_of_le (complt_pos h j hs1) (win_ge h j hs0)
  have h1 := hp.2.2.2 ((lowBid μ + p.2) / 2)
  rcases hp.2.2.1.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hz : (p.1 - p.2) * winProb μ sel j p.2 = 0 := by rw [heq, sub_self, zero_mul]
    have := mul_pos (show 0 < p.1 - (lowBid μ + p.2) / 2 by linarith) hW
    linarith

lemma s1q (h : FPEq μ sel V) {k : Fin (n + 1)} {q : ℝ × ℝ} (hq : Good μ sel V k q) {s₀ : ℝ}
    (h0 : lowBid μ < s₀) (h0q : s₀ < q.2) :
    (q.2 - s₀) * compCDFlt μ k s₀ ≤ q.1 - q.2 := by
  have hs0 : 0 ≤ s₀ := (lowBid_nonneg μ).trans h0.le
  have hv := hq.2.2.1
  calc (q.2 - s₀) * compCDFlt μ k s₀ ≤ (q.2 - s₀) * winProb μ sel k s₀ :=
        mul_le_mul_of_nonneg_left (win_ge h k hs0) (by linarith)
    _ ≤ (q.1 - s₀) * winProb μ sel k s₀ :=
        mul_le_mul_of_nonneg_right (by linarith) (win_nonneg h k s₀)
    _ ≤ (q.1 - q.2) * winProb μ sel k q.2 := hq.2.2.2 s₀
    _ ≤ (q.1 - q.2) * 1 := mul_le_mul_of_nonneg_left (win_le_one h k q.2) (by linarith)
    _ = q.1 - q.2 := mul_one _

/-- An atom holder at `t` above the bottom wins all ties there. -/
lemma atom_tie (h : FPEq μ sel V) {i : Fin (n + 1)} {t : ℝ} (ht : lowBid μ < t)
    (hi : μ i {p : ℝ × ℝ | p.2 = t} ≠ 0) : compCDF μ i t ≤ winProb μ sel i t := by
  have := h.prob
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hpt, hp⟩ := exists_good h i hi
  have hpt' : p.2 = t := hpt
  have hvt : t < p.1 := hpt' ▸ s1 h hp (hpt' ▸ ht)
  have ht0 : 0 ≤ t := (lowBid_nonneg μ).trans ht.le
  set x := p.1 - t with hx
  set g := compCDF μ i t with hg
  set w := winProb μ sel i t with hw
  have hx0 : 0 < x := by linarith
  have hg0 : 0 < g := comp_pos h i ht
  have hw0 : 0 ≤ w := win_nonneg h i t
  set δ := x * (g - w) / (2 * g) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδg : δ * g = x * (g - w) / 2 := by rw [hδ]; field_simp
  have hδx : δ ≤ x / 2 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hW : g ≤ winProb μ sel i (t + δ) :=
    (comp_le_lt μ i (by linarith : t < t + δ)).trans (win_ge h i (by linarith))
  have h1 := hp.2.2.2 (t + δ)
  rw [hpt'] at h1
  have h2 : (x - δ) * g ≤ (x - δ) * winProb μ sel i (t + δ) :=
    mul_le_mul_of_nonneg_left hW (by linarith)
  have h3 : (p.1 - (t + δ)) = x - δ := by rw [hx]; ring
  rw [h3] at h1
  have := mul_pos hx0 (show 0 < g - w by linarith)
  nlinarith

/-- Two atoms at the same level: some atom holder loses ties. -/
lemma pair_gap (h : FPEq μ sel V) {j k : Fin (n + 1)} (hjk : j ≠ k) {t : ℝ} (ht : lowBid μ < t)
    (hj : μ j {p : ℝ × ℝ | p.2 = t} ≠ 0) (hk : μ k {p : ℝ × ℝ | p.2 = t} ≠ 0) :
    0 < (compCDF μ j t - winProb μ sel j t) + (compCDF μ k t - winProb μ sel k t) := by
  have := h.prob
  have ht0 : 0 ≤ t := (lowBid_nonneg μ).trans ht.le
  let s : Fin (n + 1) → Set ℝ := fun i => if i = j ∨ i = k then {t} else Set.Iic t
  have hsm : ∀ i, MeasurableSet (s i) := fun i => by
    simp only [s]; split_ifs; exacts [measurableSet_singleton t, measurableSet_Iic]
  have hDm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hsm
  have hDpos : 0 < (PB μ).real (Set.univ.pi s) := by
    rw [measureReal_def, Measure.pi_pi]
    apply ENNReal.toReal_pos _ (ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _))
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Measure.map_apply measurable_snd (hsm i)]
    simp only [s]
    split_ifs with h1
    · rcases h1 with h1 | h1
      · subst h1; exact hj
      · subst h1; exact hk
    · intro h0
      have := bid_pos h i ht
      unfold bidCDF at this
      have h0' : μ i {p : ℝ × ℝ | p.2 ≤ t} = 0 := h0
      rw [h0', ENNReal.toReal_zero] at this
      exact lt_irrefl _ this
  have e1 : ∀ i, compCDF μ i t - winProb μ sel i t = ∫ bs, ((Sbox i (Set.Iic t)).indicator
      (1 : (Fin (n + 1) → ℝ) → ℝ) bs - sel (Function.update bs i t) i) ∂(PB μ) := by
    intro i
    rw [integral_sub (ind_integrable i measurableSet_Iic) (win_integrable h i t),
      int_box μ i _ measurableSet_Iic, win_eq h i ht0]
    rfl
  have i1 : Integrable (fun bs => (Sbox j (Set.Iic t)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs
      - sel (Function.update bs j t) j) (PB μ) :=
    (ind_integrable j measurableSet_Iic).sub (win_integrable h j t)
  have i2 : Integrable (fun bs => (Sbox k (Set.Iic t)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) bs
      - sel (Function.update bs k t) k) (PB μ) :=
    (ind_integrable k measurableSet_Iic).sub (win_integrable h k t)
  rw [e1 j, e1 k, ← integral_add i1 i2]
  rw [← integral_indicator_one hDm] at hDpos
  refine lt_of_lt_of_le hDpos (integral_mono ((integrable_const (1 : ℝ)).indicator hDm)
    (i1.add i2) (fun bs => ?_))
  have pj := pt_le h j t bs
  have pk := pt_le h k t bs
  by_cases hb : bs ∈ Set.univ.pi s
  · have hb' : ∀ i, bs i ∈ s i := fun i => hb i (Set.mem_univ i)
    have hbj : bs j = t := by
      have := hb' j; simp only [s, true_or, if_true, Set.mem_singleton_iff] at this; exact this
    have hbk : bs k = t := by
      have := hb' k; simp only [s, or_true, if_true, Set.mem_singleton_iff] at this; exact this
    have hle : ∀ i, bs i ≤ t := fun i => by
      have := hb' i; simp only [s] at this
      split_ifs at this
      · exact le_of_eq (Set.mem_singleton_iff.mp this)
      · exact this
    have hIj : ∀ i, bs ∈ Sbox i (Set.Iic t) := fun i => by
      simp only [Sbox, Set.mem_univ_pi]; intro m; split_ifs
      · trivial
      · exact hle m
    rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hIj j), Set.indicator_of_mem (hIj k)]
    have u1 : Function.update bs j t = bs := by rw [← hbj]; exact Function.update_eq_self j bs
    have u2 : Function.update bs k t = bs := by rw [← hbk]; exact Function.update_eq_self k bs
    simp only [Pi.one_apply]
    rw [u1, u2]
    have hsum : sel bs j + sel bs k ≤ 1 := by
      rw [← h.sel_sum bs, ← Finset.sum_pair hjk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => h.sel_nonneg bs i)
    linarith
  · rw [Set.indicator_of_notMem hb]
    linarith

lemma comp_gap (h : FPEq μ sel V) {j k : Fin (n + 1)} (hjk : j ≠ k) {s t : ℝ} (hst : s < t) :
    compCDF μ k s + (μ j {p : ℝ × ℝ | p.2 = t}).toReal *
      ∏ i ∈ (Finset.univ.erase k).erase j, bidCDF μ i t ≤ compCDF μ k t := by
  have := h.prob
  have hjm : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩
  unfold compCDF
  rw [← Finset.mul_prod_erase _ _ hjm, ← Finset.mul_prod_erase _ _ hjm]
  have hB : bidCDF μ j s + (μ j {p : ℝ × ℝ | p.2 = t}).toReal ≤ bidCDF μ j t := by
    unfold bidCDF
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (Set.disjoint_left.2 (fun p h1 h2 => by
        have h1' : p.2 ≤ s := h1
        have h2' : p.2 = t := h2
        linarith))
        (show MeasurableSet {p : ℝ × ℝ | p.2 = t} from measurable_snd (measurableSet_singleton t))]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp => by
      rcases hp with hp | hp
      · exact le_trans hp hst.le
      · exact le_of_eq hp))
  have hcs : ∏ i ∈ (Finset.univ.erase k).erase j, bidCDF μ i s ≤
      ∏ i ∈ (Finset.univ.erase k).erase j, bidCDF μ i t :=
    Finset.prod_le_prod (fun i _ => bidCDF_nonneg μ i s) (fun i _ => bidCDF_mono μ i hst.le)
  have hct : 0 ≤ ∏ i ∈ (Finset.univ.erase k).erase j, bidCDF μ i t :=
    Finset.prod_nonneg (fun i _ => bidCDF_nonneg μ i t)
  have hBs0 := bidCDF_nonneg μ j s
  have e1 := mul_le_mul_of_nonneg_left hcs hBs0
  have e2 := mul_le_mul_of_nonneg_right hB hct
  nlinarith

lemma single_gap (h : FPEq μ sel V) {j k : Fin (n + 1)} (hkj : k ≠ j) {t : ℝ}
    (ht : lowBid μ < t) (hj : μ j {p : ℝ × ℝ | p.2 = t} ≠ 0) :
    ∃ δ₀ > 0, μ k {p : ℝ × ℝ | p.2 ∈ Set.Ioo (t - δ₀) t} = 0 := by
  have := h.prob
  set γ := lowBid μ with hγ
  set s₀ := (γ + t) / 2 with hs₀
  set s₁ := (s₀ + t) / 2 with hs₁
  set a := (μ j {p : ℝ × ℝ | p.2 = t}).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hj (measure_ne_top _ _)
  set c := ∏ i ∈ (Finset.univ.erase k).erase j, bidCDF μ i t with hc
  have hc0 : 0 < c := Finset.prod_pos (fun i _ => bid_pos h i ht)
  have hγs₀ : γ < s₀ := by linarith
  set η := (s₁ - s₀) * compCDFlt μ k s₀ with hη
  have hη0 : 0 < η := mul_pos (by linarith) (complt_pos h k hγs₀)
  set δ₀ := min (t - s₁) (min (η / 4) (a * c * η / 4)) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  refine ⟨δ₀, hδ₀pos, ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.good k] with q hq hmem
  obtain ⟨hlo, hhi⟩ := hmem
  have hδ1 : δ₀ ≤ t - s₁ := min_le_left _ _
  have hδ2 : δ₀ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ₀ ≤ a * c * η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hs1q : s₁ < q.2 := by linarith
  have hS1 := s1q h hq hγs₀ (by linarith : s₀ < q.2)
  have hηle : η ≤ q.1 - q.2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (compCDFlt_nonneg μ k s₀)) hS1
  have hγ0 : 0 ≤ γ := lowBid_nonneg μ
  have hgap : winProb μ sel k q.2 + a * c ≤ winProb μ sel k (t + δ₀) := by
    have g1 := win_le h k q.2
    have g2 := comp_gap h (Ne.symm hkj) hhi
    have g3 : compCDF μ k t ≤ compCDFlt μ k (t + δ₀) := comp_le_lt μ k (by linarith)
    have g4 := win_ge h k (show 0 ≤ t + δ₀ by linarith)
    linarith
  have hgood := hq.2.2.2 (t + δ₀)
  have hW1 := win_le_one h k q.2
  have hW0 := win_nonneg h k q.2
  have hX : η / 2 ≤ q.1 - (t + δ₀) := by linarith
  have h3 : (q.1 - (t + δ₀)) * (winProb μ sel k q.2 + a * c) ≤
      (q.1 - (t + δ₀)) * winProb μ sel k (t + δ₀) :=
    mul_le_mul_of_nonneg_left hgap (by linarith)
  have h4 : (q.1 - (t + δ₀)) * (a * c) ≤ (t + δ₀ - q.2) * winProb μ sel k q.2 := by nlinarith
  have h5 : (t + δ₀ - q.2) * winProb μ sel k q.2 ≤ (t + δ₀ - q.2) * 1 :=
    mul_le_mul_of_nonneg_left hW1 (by linarith)
  have h6 : (η / 2) * (a * c) ≤ (q.1 - (t + δ₀)) * (a * c) :=
    mul_le_mul_of_nonneg_right hX (by positivity)
  nlinarith

lemma noatom (h : FPEq μ sel V) (j : Fin (n + 1)) (t : ℝ) (ht : lowBid μ < t) :
    μ j {p : ℝ × ℝ | p.2 = t} = 0 := by
  have := h.prob
  by_contra hj
  by_cases hk : ∃ k, k ≠ j ∧ μ k {p : ℝ × ℝ | p.2 = t} ≠ 0
  · obtain ⟨k, hkj, hk⟩ := hk
    have hgap := pair_gap h (Ne.symm hkj) ht hj hk
    have e1 := atom_tie h ht hj
    have e2 := atom_tie h ht hk
    linarith
  · push Not at hk
    obtain ⟨p, hpt, hp⟩ := exists_good h j hj
    have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ k, k ≠ j → μ k {q : ℝ × ℝ | q.2 ∈ Set.Ioo (t - δ) t} = 0 := by
      rw [Filter.eventually_all]
      intro k
      by_cases hkj : k = j
      · exact Filter.Eventually.of_forall (fun _ hh => absurd hkj hh)
      · obtain ⟨δ₀, hδ₀, hz⟩ := single_gap h hkj ht hj
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ _
        refine measure_mono_null (fun q (hq : q.2 ∈ Set.Ioo (t - δ) t) =>
          (show q.2 ∈ Set.Ioo (t - δ₀) t from ⟨?_, hq.2⟩)) hz
        have := hq.1; have := hδ.2; linarith
    have hev2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioo 0 (t - lowBid μ) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨δ, hz, hδ⟩ := (hev.and hev2).exists
    obtain ⟨hδ0, hδt⟩ := hδ
    set u := t - δ / 2 with hu_def
    have hu : lowBid μ < u := by linarith
    have hu0 : 0 ≤ u := (lowBid_nonneg μ).trans hu.le
    have hG : compCDF μ j t ≤ compCDFlt μ j u := by
      unfold compCDF compCDFlt
      apply Finset.prod_le_prod (fun i _ => bidCDF_nonneg μ i t)
      intro i hi
      have hij := Finset.ne_of_mem_erase hi
      unfold bidCDF bidCDFlt
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      calc μ i {q : ℝ × ℝ | q.2 ≤ t}
          ≤ μ i ({q : ℝ × ℝ | q.2 < u} ∪ {q : ℝ × ℝ | q.2 ∈ Set.Ioo (t - δ) t} ∪
              {q : ℝ × ℝ | q.2 = t}) := measure_mono (fun q hq => by
            simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_Ioo] at hq ⊢
            by_cases h1 : q.2 < u
            · exact Or.inl (Or.inl h1)
            by_cases h2 : q.2 = t
            · exact Or.inr h2
            exact Or.inl (Or.inr ⟨by linarith, lt_of_le_of_ne hq h2⟩))
        _ ≤ μ i {q : ℝ × ℝ | q.2 < u} + μ i {q : ℝ × ℝ | q.2 ∈ Set.Ioo (t - δ) t} +
              μ i {q : ℝ × ℝ | q.2 = t} :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ = μ i {q : ℝ × ℝ | q.2 < u} := by rw [hz i hij, hk i hij, add_zero, add_zero]
    have hW1 : winProb μ sel j t ≤ winProb μ sel j u :=
      (win_le h j t).trans (hG.trans (win_ge h j hu0))
    have hWpos : 0 < winProb μ sel j u := lt_of_lt_of_le (complt_pos h j hu) (win_ge h j hu0)
    have hg := hp.2.2.2 u
    have hpt' : p.2 = t := hpt
    rw [hpt'] at hg
    have hvt : t ≤ p.1 := hpt' ▸ hp.2.2.1
    have h7 := mul_le_mul_of_nonneg_left hW1 (sub_nonneg.2 hvt)
    have hd : 0 < (t - u) * winProb μ sel j u := mul_pos (by linarith) hWpos
    nlinarith

lemma mono_part (h : FPEq μ sel V) (j : Fin (n + 1)) :
    ∀ᵐ p ∂(μ j), ∀ᵐ q ∂(μ j), lowBid μ < p.2 → q.2 < p.2 → q.1 ≤ p.1 := by
  have := h.prob
  filter_upwards [h.good j] with p hp
  filter_upwards [h.good j] with q hq
  intro hpb hqp
  by_contra hcon
  push Not at hcon
  have hp0 : 0 ≤ p.2 := (lowBid_nonneg μ).trans hpb.le
  have hw : 0 < winProb μ sel j p.2 := lt_of_lt_of_le (complt_pos h j hpb) (win_ge h j hp0)
  have hmon : winProb μ sel j q.2 ≤ winProb μ sel j p.2 := win_mono h j hqp.le
  have h1 := hp.2.2.2 q.2
  have h2 := hq.2.2.2 p.2
  have h3 : (q.1 - p.1) * (winProb μ sel j p.2 - winProb μ sel j q.2) ≤ 0 := by nlinarith
  have h4 : winProb μ sel j p.2 ≤ winProb μ sel j q.2 := by
    by_contra hh
    push Not at hh
    have := mul_pos (sub_pos.2 hcon) (sub_pos.2 hh)
    linarith
  have h5 : winProb μ sel j q.2 = winProb μ sel j p.2 := le_antisymm hmon h4
  rw [h5] at h1
  have := mul_pos (sub_pos.2 hqp) hw
  nlinarith

lemma comp_eq (h : FPEq μ sel V) (j : Fin (n + 1)) {t : ℝ} (ht : lowBid μ < t) :
    compCDFlt μ j t = compCDF μ j t := by
  have := h.prob
  unfold compCDF compCDFlt
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold bidCDF bidCDFlt
  congr 1
  apply le_antisymm (measure_mono (fun p (hp : p.2 < t) => le_of_lt hp) :
    μ i {p : ℝ × ℝ | p.2 < t} ≤ μ i {p : ℝ × ℝ | p.2 ≤ t})
  calc μ i {p : ℝ × ℝ | p.2 ≤ t} ≤ μ i ({p : ℝ × ℝ | p.2 < t} ∪ {p : ℝ × ℝ | p.2 = t}) :=
        measure_mono (fun p hp => by
          simp only [Set.mem_union, Set.mem_setOf_eq] at hp ⊢
          exact (lt_or_eq_of_le hp))
    _ ≤ μ i {p : ℝ × ℝ | p.2 < t} + μ i {p : ℝ × ℝ | p.2 = t} := measure_union_le _ _
    _ = μ i {p : ℝ × ℝ | p.2 < t} := by rw [noatom h i t ht, add_zero]

lemma win_eq_comp (h : FPEq μ sel V) (j : Fin (n + 1)) {t : ℝ} (ht : lowBid μ < t) :
    winProb μ sel j t = compCDF μ j t :=
  le_antisymm (win_le h j t)
    ((comp_eq h j ht).symm ▸ win_ge h j ((lowBid_nonneg μ).trans ht.le))

lemma win_part (h : FPEq μ sel V) (j : Fin (n + 1)) :
    ∀ᵐ p ∂(μ j), lowBid μ < p.2 → ∀ c, lowBid μ < c → c ≤ p.2 →
      (p.1 - c) * compCDF μ j c ≤ (p.1 - p.2) * compCDF μ j p.2 := by
  filter_upwards [h.good j] with p hp hpb c hc _
  have := hp.2.2.2 c
  rwa [win_eq_comp h j hc, win_eq_comp h j hpb] at this

end sel

end RBAux

theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : JLPot.FPEq μ sel V) :
    (∀ t, JLPot.lowBid μ < t → 0 < JLPot.topCDF μ t) ∧
    (∀ j t, JLPot.lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0) ∧
    (∀ j, ∀ᵐ p ∂(μ j), ∀ᵐ q ∂(μ j), JLPot.lowBid μ < p.2 → q.2 < p.2 → q.1 ≤ p.1) ∧
    (∀ j, ∀ᵐ p ∂(μ j), JLPot.lowBid μ < p.2 → ∀ c, JLPot.lowBid μ < c → c ≤ p.2 →
      (p.1 - c) * JLPot.compCDF μ j c ≤ (p.1 - p.2) * JLPot.compCDF μ j p.2) :=
  ⟨fun t ht => RBAux.top_pos h t ht, fun j t ht => RBAux.noatom h j t ht,
    RBAux.mono_part h, RBAux.win_part h⟩
