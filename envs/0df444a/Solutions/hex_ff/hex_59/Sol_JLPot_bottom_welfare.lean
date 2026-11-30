-- Prove2me | solution 1 for JLPot.bottom_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:46:15.946286+00:00
-- url     : https://prove2.me/submissions/83532a49-d8e2-4242-a513-a3eaef51cc0a

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace BWAux
open JLPot

variable {n : ℕ}

lemma sel_le_one {sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hnn : ∀ b j, 0 ≤ sel b j) (hsum : ∀ b, ∑ j, sel b j = 1) (b : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : sel b j ≤ 1 := by
  rw [← hsum b]
  exact Finset.single_le_sum (fun k _ => hnn b k) (Finset.mem_univ j)

lemma sel_eq_one {sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hnn : ∀ b j, 0 ≤ sel b j) (hsum : ∀ b, ∑ j, sel b j = 1)
    (hhi : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (b : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (h : ∀ k, k ≠ j → b k < b j) : sel b j = 1 := by
  have h0 : ∀ k, k ≠ j → sel b k = 0 := by
    intro k hk
    rcases (hnn b k).lt_or_eq with h1 | h1
    · exact absurd (hhi b k h1 j) (not_le.mpr (h k hk))
    · exact h1.symm
  rw [← hsum b, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sum_eq_zero (fun k hk => h0 k (Finset.ne_of_mem_erase hk))]
  ring

/-- box set: all coordinates other than `j` lie in `s`. -/
def boxSet (j : Fin (n + 1)) (s : Set ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.pi Set.univ (fun k => if k = j then Set.univ else s)

lemma mem_boxSet (j : Fin (n + 1)) (s : Set ℝ) (bs : Fin (n + 1) → ℝ) :
    bs ∈ boxSet j s ↔ ∀ k, k ≠ j → bs k ∈ s := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h k hk; simpa [hk] using h k
  · intro h k; split_ifs with hk
    · trivial
    · exact h k hk

lemma boxSet_meas (j : Fin (n + 1)) (s : Set ℝ) (hs : MeasurableSet s) :
    MeasurableSet (boxSet j s) := by
  refine MeasurableSet.univ_pi (fun k => ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact hs

lemma box_measure (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) (s : Set ℝ) (hs : MeasurableSet s) :
    (Measure.pi fun k => (μ k).map Prod.snd) (boxSet j s) =
      ∏ k ∈ Finset.univ.erase j, μ k {p | p.2 ∈ s} := by
  rw [boxSet, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [if_pos rfl, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
    measure_univ, one_mul]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hk), Measure.map_apply measurable_snd hs]
  rfl

lemma compCDF_eq_box (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) (t : ℝ) :
    compCDF μ j t = ((Measure.pi fun k => (μ k).map Prod.snd) (boxSet j (Set.Iic t))).toReal := by
  rw [box_measure μ j _ measurableSet_Iic, ENNReal.toReal_prod]
  rfl

lemma compCDFlt_eq_box (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) (t : ℝ) :
    compCDFlt μ j t =
      ((Measure.pi fun k => (μ k).map Prod.snd) (boxSet j (Set.Iio t))).toReal := by
  rw [box_measure μ j _ measurableSet_Iio, ENNReal.toReal_prod]
  rfl

lemma bidCDF_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (k : Fin (n + 1)) (t : ℝ) :
    0 ≤ bidCDF μ k t := ENNReal.toReal_nonneg

lemma bidCDFlt_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (k : Fin (n + 1)) (t : ℝ) :
    0 ≤ bidCDFlt μ k t := ENNReal.toReal_nonneg

lemma bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin (n + 1)) : Monotone (bidCDF μ k) := fun s t hst =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p (hp : p.2 ≤ s) => hp.trans hst)

lemma bidCDF_le_lt (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin (n + 1)) {s t : ℝ} (hst : s < t) : bidCDF μ k s ≤ bidCDFlt μ k t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p (hp : p.2 ≤ s) =>
    (show p.2 < t from hp.trans_lt hst))

lemma bidCDFlt_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin (n + 1)) : Monotone (bidCDFlt μ k) := fun s t hst =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p (hp : p.2 < s) =>
    (show p.2 < t from hp.trans_le hst))

lemma compCDF_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) :
    0 ≤ compCDF μ j t := Finset.prod_nonneg fun k _ => bidCDF_nonneg μ k t

lemma compCDFlt_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) :
    0 ≤ compCDFlt μ j t := Finset.prod_nonneg fun k _ => bidCDFlt_nonneg μ k t

lemma compCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) : Monotone (compCDF μ j) := fun s t hst =>
  Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k s) (fun k _ => bidCDF_mono μ k hst)

lemma compCDFlt_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) : Monotone (compCDFlt μ j) := fun s t hst =>
  Finset.prod_le_prod (fun k _ => bidCDFlt_nonneg μ k s) (fun k _ => bidCDFlt_mono μ k hst)

lemma compCDF_le_lt (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) {s t : ℝ} (hst : s < t) : compCDF μ j s ≤ compCDFlt μ j t :=
  Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k s) (fun k _ => bidCDF_le_lt μ k hst)

lemma topCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)] :
    Monotone (topCDF μ) := fun s t hst =>
  Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k s) (fun k _ => bidCDF_mono μ k hst)

lemma topCDF_eq_mul (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) :
    topCDF μ t = bidCDF μ j t * compCDF μ j t :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

lemma exists_topCDF_pos (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)] :
    ∃ t, 0 < topCDF μ t := by
  have hk : ∀ k, ∃ m : ℕ, 0 < bidCDF μ k m := by
    intro k
    by_contra hcon
    push Not at hcon
    have h0 : ∀ m : ℕ, μ k {p : ℝ × ℝ | p.2 ≤ m} = 0 := by
      intro m
      have := le_antisymm (hcon m) (bidCDF_nonneg μ k m)
      rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have hu : (Set.univ : Set (ℝ × ℝ)) ⊆ ⋃ m : ℕ, {p : ℝ × ℝ | p.2 ≤ m} := by
      intro p _
      obtain ⟨m, hm⟩ := exists_nat_ge p.2
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := measure_mono_null hu (measure_iUnion_null h0)
    simp at this
  choose m hm using hk
  refine ⟨∑ k, (m k : ℝ), Finset.prod_pos fun k _ => ?_⟩
  refine (hm k).trans_le (bidCDF_mono μ k ?_)
  exact Finset.single_le_sum (f := fun k => (m k : ℝ)) (fun i _ => Nat.cast_nonneg _)
    (Finset.mem_univ k)

lemma lowBid_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) : 0 ≤ lowBid μ := le_max_left _ _

lemma topCDF_pos (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (t : ℝ) (ht : lowBid μ < t) : 0 < topCDF μ t := by
  set S := {t : ℝ | 0 < topCDF μ t}
  have hne : S.Nonempty := exists_topCDF_pos μ
  have hlt : sInf S < t := lt_of_le_of_lt (le_max_right _ _) ht
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ S, s < t := by
    by_cases hb : BddBelow S
    · exact exists_lt_of_csInf_lt hne hlt
    · exact not_bddBelow_iff.1 hb t
  exact lt_of_lt_of_le hs (topCDF_mono μ hst.le)

lemma topCDF_zero (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (hg : 0 < lowBid μ)
    (t : ℝ) (ht : t < lowBid μ) : topCDF μ t = 0 := by
  set S := {t : ℝ | 0 < topCDF μ t}
  have hS : lowBid μ = sInf S := by
    rcases le_total 0 (sInf S) with h | h
    · exact max_eq_right h
    · exfalso; have : lowBid μ = 0 := max_eq_left h
      linarith
  have hb : BddBelow S := by
    by_contra hb
    have : sInf S = 0 := Real.sInf_of_not_bddBelow hb
    linarith
  refine le_antisymm ?_ (Finset.prod_nonneg fun k _ => bidCDF_nonneg μ k t)
  by_contra hpos
  push Not at hpos
  have := csInf_le hb (show t ∈ S from hpos)
  linarith

lemma compCDFlt_pos (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) (a : ℝ) (ha : lowBid μ < a) : 0 < compCDFlt μ j a := by
  have h1 : lowBid μ < (lowBid μ + a) / 2 := by linarith
  have h2 : (lowBid μ + a) / 2 < a := by linarith
  have htop := topCDF_pos μ _ h1
  refine Finset.prod_pos fun k _ => ?_
  have hk : bidCDF μ k ((lowBid μ + a) / 2) ≠ 0 := by
    intro h0
    have : topCDF μ ((lowBid μ + a) / 2) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_ne (bidCDF_nonneg μ k _) (Ne.symm hk))
    (bidCDF_le_lt μ k h2)

lemma sel_upd_le_box (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hnn : ∀ b j, 0 ≤ sel b j) (hsum : ∀ b, ∑ j, sel b j = 1)
    (hhi : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (j : Fin (n + 1)) (a : ℝ)
    (bs : Fin (n + 1) → ℝ) :
    sel (Function.update bs j a) j ≤ (boxSet j (Set.Iic a)).indicator 1 bs := by
  by_cases hb : bs ∈ boxSet j (Set.Iic a)
  · rw [Set.indicator_of_mem hb, Pi.one_apply]
    exact sel_le_one hnn hsum _ _
  · rw [Set.indicator_of_notMem hb]
    by_contra hpos
    push Not at hpos
    apply hb
    rw [mem_boxSet]
    intro k hk
    have := hhi _ j hpos k
    rw [Function.update_self, Function.update_of_ne hk] at this
    exact this


lemma ae_cdf_pos (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂ν, 0 < (ν {q : ℝ × ℝ | q.2 ≤ p.2}).toReal := by
  set T := {t : ℝ | ν {q : ℝ × ℝ | q.2 ≤ t} = 0}
  have hdown : ∀ s t, t ∈ T → s ≤ t → s ∈ T := fun s t ht hst =>
    measure_mono_null (fun q (hq : q.2 ≤ s) => (show q.2 ≤ t from hq.trans hst)) ht
  set A := ⋃ r : ℚ, {p : ℝ × ℝ | p.2 ≤ r ∧ (r : ℝ) ∈ T}
  set B := {p : ℝ × ℝ | p.2 ∈ T ∧ ∀ t ∈ T, t ≤ p.2}
  have hA : ν A = 0 := by
    refine measure_iUnion_null fun r => ?_
    by_cases hr : (r : ℝ) ∈ T
    · exact measure_mono_null (fun q hq => (show q.2 ≤ r from hq.1)) hr
    · have : {p : ℝ × ℝ | p.2 ≤ r ∧ (r : ℝ) ∈ T} = ∅ := by
        ext p; simp [hr]
      rw [this, measure_empty]
  have hB : ν B = 0 := by
    rcases Set.eq_empty_or_nonempty B with hB | ⟨p0, hp0⟩
    · rw [hB, measure_empty]
    · refine measure_mono_null (fun p hp => ?_) hp0.1
      exact (show p.2 ≤ p0.2 from hp0.2 _ hp.1)
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_union_null hA hB))
  have hp' : p.2 ∈ T := by
    simp only [Set.mem_ofPred_eq, not_lt] at hp
    have := le_antisymm hp ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  by_cases hex : ∃ t ∈ T, p.2 < t
  · obtain ⟨t, ht, hpt⟩ := hex
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hpt
    exact Or.inl (Set.mem_iUnion.2 ⟨r, hr1.le, hdown _ _ ht hr2.le⟩)
  · push Not at hex
    exact Or.inr ⟨hp', hex⟩

lemma bids_meas : Measurable fun x : Fin (n + 1) → ℝ × ℝ => fun k => (x k).2 :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply k).snd

lemma map_bids (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)] : (Measure.pi μ).map (fun x : Fin (n + 1) → ℝ × ℝ => fun k => (x k).2) =
    Measure.pi fun k => (μ k).map Prod.snd :=
  Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)

section W
variable (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
  (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
  (hmeas : ∀ j, Measurable fun b => sel b j) (hnn : ∀ b j, 0 ≤ sel b j)
  (hsum : ∀ b, ∑ j, sel b j = 1) (hhi : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j)
include hmeas hnn hsum

lemma integrable_sel_upd (j : Fin (n + 1)) (a : ℝ) :
    Integrable (fun bs => sel (Function.update bs j a) j)
      (Measure.pi fun k => (μ k).map Prod.snd) := by
  refine Integrable.of_bound ((hmeas j).comp measurable_update_left).aestronglyMeasurable 1
    (ae_of_all _ fun bs => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hnn (Function.update bs j a) j], sel_le_one hnn hsum _ _⟩

include hhi

lemma winProb_ge (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    compCDFlt μ j a ≤ winProb μ sel j a := by
  rw [compCDFlt_eq_box, winProb, if_pos ha, ← measureReal_def,
    ← integral_indicator_one (boxSet_meas j _ measurableSet_Iio)]
  refine integral_mono ((integrable_const (1:ℝ)).indicator (boxSet_meas j _ measurableSet_Iio))
    (integrable_sel_upd μ sel hmeas hnn hsum j a) (fun bs => ?_)
  by_cases hb : bs ∈ boxSet j (Set.Iio a)
  · rw [Set.indicator_of_mem hb, Pi.one_apply]
    refine le_of_eq (sel_eq_one hnn hsum hhi _ j fun k hk => ?_).symm
    rw [Function.update_self, Function.update_of_ne hk]
    exact (mem_boxSet j _ bs).1 hb k hk
  · rw [Set.indicator_of_notMem hb]
    exact hnn _ _

lemma winProb_le (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    winProb μ sel j a ≤ compCDF μ j a := by
  rw [compCDF_eq_box, winProb, if_pos ha, ← measureReal_def,
    ← integral_indicator_one (boxSet_meas j _ measurableSet_Iic)]
  refine integral_mono (integrable_sel_upd μ sel hmeas hnn hsum j a)
    ((integrable_const (1:ℝ)).indicator (boxSet_meas j _ measurableSet_Iic)) (fun bs => ?_)
  exact sel_upd_le_box sel hnn hsum hhi j a bs

lemma winProb_nonneg (j : Fin (n + 1)) (a : ℝ) : 0 ≤ winProb μ sel j a := by
  rcases le_or_gt 0 a with ha | ha
  · exact (compCDFlt_nonneg μ j a).trans (winProb_ge μ sel hmeas hnn hsum hhi j a ha)
  · simp [winProb, not_le.2 ha]

variable {μ sel} in
lemma type_S0 (j : Fin (n + 1)) (v b : ℝ)
    (hgood : ∀ a, (v - a) * winProb μ sel j a ≤ (v - b) * winProb μ sel j b)
    (hb : b < 0) (hc : 0 < compCDFlt μ j 0) (hv0 : 0 ≤ v) : v = 0 := by
  by_contra hv
  have hv' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
  have hW0 : winProb μ sel j b = 0 := by simp [winProb, not_le.2 hb]
  have h1 := hgood (v / 2)
  rw [hW0, mul_zero] at h1
  have h2 : compCDFlt μ j 0 ≤ winProb μ sel j (v / 2) :=
    (compCDFlt_mono μ j (by linarith)).trans (winProb_ge μ sel hmeas hnn hsum hhi j _ (by linarith))
  have : 0 < (v - v / 2) * winProb μ sel j (v / 2) := mul_pos (by linarith) (by linarith)
  linarith

variable {μ sel} in
lemma type_W_ge (j : Fin (n + 1)) (v b : ℝ)
    (hgood : ∀ a, (v - a) * winProb μ sel j a ≤ (v - b) * winProb μ sel j b)
    (hb : 0 ≤ b) (hbv : b < v) : compCDF μ j b ≤ winProb μ sel j b := by
  have ht : Filter.Tendsto (fun t => (v - t) * compCDF μ j b) (nhdsWithin b (Set.Ioi b))
      (nhds ((v - b) * compCDF μ j b)) :=
    (((continuous_const.sub continuous_id).mul continuous_const).tendsto b).mono_left
      nhdsWithin_le_nhds
  have hle : (v - b) * compCDF μ j b ≤ (v - b) * winProb μ sel j b := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hbv] with t ht
    have h1 : compCDF μ j b ≤ winProb μ sel j t :=
      (compCDF_le_lt μ j ht.1).trans (winProb_ge μ sel hmeas hnn hsum hhi j t (by linarith [ht.1]))
    calc (v - t) * compCDF μ j b ≤ (v - t) * winProb μ sel j t :=
          mul_le_mul_of_nonneg_left h1 (by linarith [ht.2])
      _ ≤ _ := hgood t
  exact le_of_mul_le_mul_left hle (by linarith)

variable {μ sel} in
lemma type_v_gt (j : Fin (n + 1)) (v b : ℝ)
    (hgood : ∀ a, (v - a) * winProb μ sel j a ≤ (v - b) * winProb μ sel j b)
    (hgb : lowBid μ < b) (hbv : b ≤ v) : b < v := by
  by_contra hvb
  have hveq : v = b := le_antisymm (not_lt.1 hvb) hbv
  set a := (lowBid μ + b) / 2
  have ha1 : lowBid μ < a := by simp only [a]; linarith
  have ha2 : a < b := by simp only [a]; linarith
  have h0 := lowBid_nonneg μ
  have hc := compCDFlt_pos μ j a ha1
  have hw := winProb_ge μ sel hmeas hnn hsum hhi j a (by linarith)
  have h1 := hgood a
  rw [hveq, sub_self, zero_mul] at h1
  have : 0 < (b - a) * winProb μ sel j a := mul_pos (by linarith) (by linarith)
  linarith

variable {μ sel} in
lemma type_S8a (j : Fin (n + 1)) (v b : ℝ)
    (hgood : ∀ a, (v - a) * winProb μ sel j a ≤ (v - b) * winProb μ sel j b)
    (hpos : 0 < bidCDF μ j b) (hgv : lowBid μ < v) (hbv : b ≤ v) : lowBid μ ≤ b := by
  by_contra hlt
  push Not at hlt
  set a := (lowBid μ + v) / 2
  have ha1 : lowBid μ < a := by simp only [a]; linarith
  have ha2 : a < v := by simp only [a]; linarith
  have h0 := lowBid_nonneg μ
  have hc := compCDFlt_pos μ j a ha1
  have hw := winProb_ge μ sel hmeas hnn hsum hhi j a (by linarith)
  have h1 := hgood a
  have hpa : 0 < (v - a) * winProb μ sel j a := mul_pos (by linarith) (by linarith)
  have hWb : 0 < winProb μ sel j b := by
    by_contra hW
    push Not at hW
    have : (v - b) * winProb μ sel j b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hW
    linarith
  have hb0 : 0 ≤ b := by
    by_contra hb0
    push Not at hb0
    have : winProb μ sel j b = 0 := by simp [winProb, not_le.2 hb0]
    linarith
  have hG : 0 < compCDF μ j b :=
    lt_of_lt_of_le hWb (winProb_le μ sel hmeas hnn hsum hhi j b hb0)
  have hg : 0 < lowBid μ := lt_of_le_of_lt hb0 hlt
  have hz := topCDF_zero μ hg b hlt
  rw [topCDF_eq_mul μ j] at hz
  have : 0 < bidCDF μ j b * compCDF μ j b := mul_pos hpos hG
  linarith

lemma S8b_Q (j : Fin (n + 1)) (g : ℝ) (hg : 0 ≤ g)
    (hG : compCDF μ j g ≤ winProb μ sel j g) :
    ∀ᵐ bs ∂(Measure.pi fun k => (μ k).map Prod.snd),
      bs ∈ boxSet j (Set.Iic g) → sel (Function.update bs j g) j = 1 := by
  set Q := Measure.pi fun k => (μ k).map Prod.snd
  set f := fun bs : Fin (n + 1) → ℝ =>
    (boxSet j (Set.Iic g)).indicator 1 bs - sel (Function.update bs j g) j with hf
  have hf0 : 0 ≤ f := fun bs => sub_nonneg.2 (sel_upd_le_box sel hnn hsum hhi j g bs)
  have hi1 : Integrable ((boxSet j (Set.Iic g)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) Q :=
    (integrable_const (1:ℝ)).indicator (boxSet_meas j _ measurableSet_Iic)
  have hfi : Integrable f Q := hi1.sub (integrable_sel_upd μ sel hmeas hnn hsum j g)
  have hint : ∫ bs, f bs ∂Q = compCDF μ j g - winProb μ sel j g := by
    rw [hf, integral_sub hi1 (integrable_sel_upd μ sel hmeas hnn hsum j g),
      integral_indicator_one (boxSet_meas j _ measurableSet_Iic), compCDF_eq_box, winProb,
      if_pos hg, measureReal_def]
  have hzero : ∫ bs, f bs ∂Q = 0 :=
    le_antisymm (by rw [hint]; linarith) (integral_nonneg hf0)
  have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).1 hzero
  filter_upwards [hae] with bs hbs hmem
  simp only [hf, Pi.zero_apply, Set.indicator_of_mem hmem, Pi.one_apply] at hbs
  linarith

lemma S8b_P (j : Fin (n + 1)) (g : ℝ) (hg : 0 ≤ g)
    (hG : compCDF μ j g ≤ winProb μ sel j g) :
    ∀ᵐ x ∂(Measure.pi μ), (x j).2 = g → (∀ k, (x k).2 ≤ g) →
      sel (fun k => (x k).2) j = 1 := by
  have hQ := S8b_Q μ sel hmeas hnn hsum hhi j g hg hG
  rw [← map_bids (n := n) μ] at hQ
  have hP := ae_of_ae_map (bids_meas (n := n)).aemeasurable hQ
  filter_upwards [hP] with x hx hxj hall
  have hupd : Function.update (fun k => (x k).2) j g = fun k => (x k).2 := by
    rw [← hxj]; exact Function.update_eq_self _ _
  have := hx ((mem_boxSet j _ _).2 fun k _ => hall k)
  rwa [hupd] at this

lemma winProb_insert (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    winProb μ sel j a = ∫ y, sel (Fin.insertNth j a (fun k => (y k).2)) j
      ∂(Measure.pi fun k => μ (j.succAbove k)) := by
  have hprob : ∀ k, IsProbabilityMeasure ((μ k).map Prod.snd) := fun k =>
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set eb := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hmpb := measurePreserving_piFinSuccAbove (fun k => (μ k).map Prod.snd) j
  have hsymm : ∀ z : ℝ × (Fin n → ℝ), eb.symm z = Fin.insertNth j z.1 z.2 := fun z => rfl
  have hK : Measurable fun w : Fin n → ℝ => sel (Fin.insertNth j a w) j := by
    have : Measurable fun w : Fin n → ℝ => eb.symm (a, w) :=
      eb.symm.measurable.comp measurable_prodMk_left
    simp only [hsymm] at this
    exact (hmeas j).comp this
  rw [winProb, if_pos ha, ← (MeasurePreserving.symm eb hmpb).integral_comp']
  simp only [hsymm, Fin.update_insertNth]
  rw [integral_fun_snd (fun w => sel (Fin.insertNth j a w) j), probReal_univ, one_smul,
    ← Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable),
    integral_map (measurable_pi_lambda _ fun k => (measurable_pi_apply k).snd).aemeasurable
      hK.aestronglyMeasurable]

end W

lemma term_bound (c : Prop) [Decidable c] (v s V : ℝ) (hv0 : 0 ≤ v) (hvV : v ≤ V) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : ‖(if c then v * s else 0)‖ ≤ V := by
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv0 hs0)]
    nlinarith
  · simp only [norm_zero]; linarith

lemma bidCDF_le_one (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (k : Fin (n + 1)) (t : ℝ) : bidCDF μ k t ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)

lemma compCDF_le_one (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (j : Fin (n + 1)) (t : ℝ) : compCDF μ j t ≤ 1 :=
  Finset.prod_le_one (fun k _ => bidCDF_nonneg μ k t) (fun k _ => bidCDF_le_one μ k t)

lemma maxVal_meas : Measurable (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j (x : Fin (n + 1) → ℝ × ℝ) => (x j).1) := by
    funext x; simp [maxVal, Finset.sup'_apply]
  rw [this]; exact Finset.measurable_sup' _ fun j _ => (measurable_pi_apply j).fst

lemma maxBid_meas : Measurable (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j (x : Fin (n + 1) → ℝ × ℝ) => (x j).2) := by
    funext x; simp [maxBid, Finset.sup'_apply]
  rw [this]; exact Finset.measurable_sup' _ fun j _ => (measurable_pi_apply j).snd

section Main
variable {μ : Fin (n + 1) → Measure (ℝ × ℝ)} {sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {V : ℝ}

lemma ae_vals (h : FPEq μ sel V) :
    ∀ᵐ x ∂(Measure.pi μ), ∀ j, 0 ≤ (x j).1 ∧ (x j).1 ≤ V := by
  have := h.prob
  refine ae_all_iff.2 fun j => ?_
  filter_upwards [(Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (h.good j)]
    with x hx using ⟨hx.1, hx.2.1⟩

lemma integrable_F (h : FPEq μ sel V) (j : Fin (n + 1)) (g : ℝ) :
    Integrable (fun x : Fin (n + 1) → ℝ × ℝ =>
      if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) (Measure.pi μ) := by
  have := h.prob
  refine Integrable.of_bound ?_ V ?_
  · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j).snd)
      ((measurable_pi_apply j).fst.mul ((h.sel_meas j).comp bids_meas)) measurable_const
      ).aestronglyMeasurable
  · filter_upwards [ae_vals h] with x hx
    exact term_bound _ _ _ V (hx j).1 (hx j).2 (h.sel_nonneg _ _)
      (sel_le_one h.sel_nonneg h.sel_sum _ _)

lemma integrable_A (h : FPEq μ sel V) (j : Fin (n + 1)) (g : ℝ) :
    Integrable (fun p : ℝ × ℝ => if g < p.2 then p.1 * compCDF μ j p.2 else 0) (μ j) := by
  have := h.prob
  refine Integrable.of_bound ?_ V ?_
  · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_fst.mul ((compCDF_mono μ j).measurable.comp measurable_snd))
      measurable_const).aestronglyMeasurable
  · filter_upwards [h.good j] with p hp
    exact term_bound _ _ _ V hp.1 hp.2.1 (compCDF_nonneg μ j _) (compCDF_le_one μ j _)

lemma integrable_B (h : FPEq μ sel V) (g : ℝ) :
    Integrable (fun x : Fin (n + 1) → ℝ × ℝ => if maxBid x ≤ g then maxVal x else 0)
      (Measure.pi μ) := by
  have := h.prob
  refine Integrable.of_bound ?_ V ?_
  · exact (Measurable.ite (measurableSet_le maxBid_meas measurable_const) maxVal_meas
      measurable_const).aestronglyMeasurable
  · filter_upwards [ae_vals h] with x hx
    have h0 : 0 ≤ maxVal x :=
      (hx 0).1.trans (Finset.le_sup' (fun j => (x j).1) (Finset.mem_univ 0))
    have h1 : maxVal x ≤ V := Finset.sup'_le _ _ fun j _ => (hx j).2
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · simp only [norm_zero]; linarith

lemma integrable_W (h : FPEq μ sel V) : Integrable (welfare sel) (Measure.pi μ) := by
  have := h.prob
  refine Integrable.of_bound ?_ (∑ _j : Fin (n + 1), V) ?_
  · have : Measurable fun x : Fin (n + 1) → ℝ × ℝ =>
        ∑ j, (if 0 ≤ (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) :=
      Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j).snd)
          ((measurable_pi_apply j).fst.mul ((h.sel_meas j).comp bids_meas)) measurable_const
    exact this.aestronglyMeasurable
  · filter_upwards [ae_vals h] with x hx
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact term_bound _ _ _ V (hx j).1 (hx j).2 (h.sel_nonneg _ _)
      (sel_le_one h.sel_nonneg h.sel_sum _ _)

lemma fubini_j (h : FPEq μ sel V) (j : Fin (n + 1)) (g : ℝ) (hg : 0 ≤ g) :
    Integrable (fun p : ℝ × ℝ => if g < p.2 then p.1 * winProb μ sel j p.2 else 0) (μ j) ∧
    ∫ x, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) ∂(Measure.pi μ) =
      ∫ p, (if g < p.2 then p.1 * winProb μ sel j p.2 else 0) ∂(μ j) := by
  have := h.prob
  set F := fun x : Fin (n + 1) → ℝ × ℝ =>
    if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0 with hF
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) j
  have hmp := measurePreserving_piFinSuccAbove μ j
  have hsymm : ∀ z : (ℝ × ℝ) × (Fin n → ℝ × ℝ), e.symm z = Fin.insertNth j z.1 z.2 :=
    fun z => rfl
  have hFi := integrable_F h j g
  have hFi' : Integrable (F ∘ e.symm) ((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) :=
    ((MeasurePreserving.symm e hmp).integrable_comp_emb e.symm.measurableEmbedding).2 hFi
  have hbids : ∀ (p : ℝ × ℝ) (y : Fin n → ℝ × ℝ),
      (fun k => (Fin.insertNth (α := fun _ => ℝ × ℝ) j p y k).2) =
        Fin.insertNth (α := fun _ => ℝ) j p.2 (fun k => (y k).2) := by
    intro p y; funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩ <;> simp
  have hinner : ∀ p : ℝ × ℝ,
      ∫ y, (F ∘ e.symm) (p, y) ∂(Measure.pi fun k => μ (j.succAbove k)) =
        if g < p.2 then p.1 * winProb μ sel j p.2 else 0 := by
    intro p
    simp only [Function.comp, hsymm, hF, Fin.insertNth_apply_same, hbids]
    by_cases hp : g < p.2
    · simp only [if_pos hp]
      rw [integral_const_mul, winProb_insert μ sel h.sel_meas h.sel_nonneg h.sel_sum
        h.sel_highest j p.2 (hg.trans hp.le)]
    · simp only [if_neg hp, integral_zero]
  refine ⟨(hFi'.integral_prod_left).congr (ae_of_all _ hinner), ?_⟩
  rw [← (MeasurePreserving.symm e hmp).integral_comp' F]
  exact (integral_prod (F ∘ e.symm) hFi').trans (integral_congr_ae (ae_of_all _ hinner))

end Main

lemma pointwise (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hnn : ∀ b j, 0 ≤ sel b j) (hsum : ∀ b, ∑ j, sel b j = 1)
    (hhi : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (g : ℝ) (hg : 0 ≤ g)
    (c d : Fin (n + 1) → ℝ) (hcd : ∀ j, c j = ∏ k ∈ Finset.univ.erase j, d k)
    (x : Fin (n + 1) → ℝ × ℝ)
    (hG : ∀ j, 0 ≤ (x j).1 ∧ (x j).2 ≤ (x j).1 ∧ ((x j).2 < 0 → 0 < c j → (x j).1 = 0) ∧
      (g < (x j).1 → g ≤ (x j).2))
    (H2 : ∀ k, d k = 0 → ¬ (x k).2 < 0) (hd : ∀ k, 0 ≤ d k)
    (H3 : 0 < g → g ≤ maxBid x)
    (H4 : ∀ j, g < (x j).1 → (x j).2 = g → (∀ k, (x k).2 ≤ g) →
      sel (fun k => (x k).2) j = 1) :
    ∑ j, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) +
      (if maxBid x ≤ g then maxVal x else 0) ≤ welfare sel x := by
  have hle : ∀ j, (x j).2 ≤ maxBid x := fun j =>
    Finset.le_sup' (fun k => (x k).2) (Finset.mem_univ j)
  have hterm : ∀ j, 0 ≤ (if 0 ≤ (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) := by
    intro j; split_ifs
    · exact mul_nonneg (hG j).1 (hnn _ _)
    · exact le_rfl
  unfold welfare
  by_cases hb : maxBid x ≤ g
  · rw [if_pos hb, Finset.sum_eq_zero (fun j _ => if_neg (not_lt.2 ((hle j).trans hb))),
      zero_add]
    by_cases hneg : maxBid x < 0
    · have hall : ∀ j, (x j).2 < 0 := fun j => (hle j).trans_lt hneg
      rw [Finset.sum_eq_zero (fun j _ => if_neg (not_le.2 (hall j)))]
      refine Finset.sup'_le _ _ fun j _ => ?_
      have hc0 : 0 ≤ c j := by rw [hcd]; exact Finset.prod_nonneg fun k _ => hd k
      rcases hc0.lt_or_eq with hc | hc
      · exact le_of_eq ((hG j).2.2.1 (hall j) hc)
      · exfalso
        rw [hcd, eq_comm, Finset.prod_eq_zero_iff] at hc
        obtain ⟨k, _, hk⟩ := hc
        exact H2 k hk (hall k)
    · push Not at hneg
      have hbeq : maxBid x = g := by
        rcases hg.lt_or_eq with hg' | hg'
        · exact le_antisymm hb (H3 hg')
        · rw [← hg'] at hb ⊢; exact le_antisymm hb hneg
      have hsel : ∀ j, 0 < sel (fun k => (x k).2) j → (x j).2 = g := by
        intro j hj
        refine le_antisymm (hbeq ▸ hle j) ?_
        rw [← hbeq]
        exact Finset.sup'_le _ _ fun k _ => hhi _ j hj k
      obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => (x k).1)
      have hMI : maxVal x = (x I).1 := hI
      by_cases hM : maxVal x ≤ g
      · calc maxVal x = ∑ j, maxVal x * sel (fun k => (x k).2) j := by
              rw [← Finset.mul_sum, hsum, mul_one]
          _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
        rcases (hnn (fun k => (x k).2) j).lt_or_eq with hj | hj
        · have hxj := hsel j hj
          rw [if_pos (by rw [hxj]; exact hg)]
          refine mul_le_mul_of_nonneg_right ?_ (hnn _ _)
          have := (hG j).2.1
          rw [hxj] at this
          exact hM.trans this
        · have h0 : maxVal x * sel (fun k => (x k).2) j = 0 := by rw [← hj, mul_zero]
          rw [h0]; exact hterm j
      · push Not at hM
        have hgI : g < (x I).1 := by rw [← hMI]; exact hM
        have hbI : (x I).2 = g := le_antisymm (by rw [← hbeq]; exact hle I) ((hG I).2.2.2 hgI)
        have hs := H4 I hgI hbI (fun k => by rw [← hbeq]; exact hle k)
        calc maxVal x = (if 0 ≤ (x I).2 then (x I).1 * sel (fun k => (x k).2) I else 0) := by
              rw [if_pos (by rw [hbI]; exact hg), hs, mul_one, hMI]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ I)
  · rw [if_neg hb, add_zero]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : g < (x j).2
    · rw [if_pos h1, if_pos (hg.trans h1.le)]
    · rw [if_neg h1]; exact hterm j

end BWAux

theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : JLPot.FPEq μ sel V) :
    (∑ j, ∫ p, (if JLPot.lowBid μ < p.2 then p.1 * JLPot.compCDF μ j p.2 else 0) ∂(μ j)) +
      ∫ x, (if JLPot.maxBid x ≤ JLPot.lowBid μ then JLPot.maxVal x else 0) ∂(Measure.pi μ) ≤
      ∫ x, JLPot.welfare sel x ∂(Measure.pi μ) := by
  open JLPot BWAux in
  have := h.prob
  set g := JLPot.lowBid μ with hgdef
  have hg : 0 ≤ g := BWAux.lowBid_nonneg μ
  have hT : ∀ j, ∀ᵐ p ∂(μ j), 0 ≤ p.1 ∧ p.2 ≤ p.1 ∧
      (p.2 < 0 → 0 < JLPot.compCDFlt μ j 0 → p.1 = 0) ∧ (g < p.1 → g ≤ p.2) := by
    intro j
    filter_upwards [h.good j, BWAux.ae_cdf_pos (μ j)] with p hp hpos
    obtain ⟨h0, _, hbv, hgood⟩ := hp
    exact ⟨h0, hbv, fun hb hc => BWAux.type_S0 h.sel_meas h.sel_nonneg h.sel_sum h.sel_highest
      j p.1 p.2 hgood hb hc h0,
      fun hgv => BWAux.type_S8a h.sel_meas h.sel_nonneg h.sel_sum h.sel_highest j p.1 p.2 hgood
        hpos hgv hbv⟩
  have hTP : ∀ᵐ x ∂(Measure.pi μ), ∀ j, (0 ≤ (x j).1 ∧ (x j).2 ≤ (x j).1 ∧
      ((x j).2 < 0 → 0 < JLPot.compCDFlt μ j 0 → (x j).1 = 0) ∧ (g < (x j).1 → g ≤ (x j).2)) :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := μ)).eventually (hT j)
  have H2 : ∀ᵐ x ∂(Measure.pi μ), ∀ k, JLPot.bidCDFlt μ k 0 = 0 → ¬ (x k).2 < 0 := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : JLPot.bidCDFlt μ k 0 = 0
    · have hnull : μ k {p : ℝ × ℝ | p.2 < 0} = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hk with h' | h'
        · exact h'
        · exact absurd h' (measure_ne_top _ _)
      have : ∀ᵐ p ∂(μ k), ¬ p.2 < 0 := by
        rw [ae_iff]; simpa using hnull
      exact (Measure.tendsto_eval_ae_ae (μ := μ)).eventually (this.mono fun p hp _ => hp)
    · exact ae_of_all _ fun x h' => absurd h' hk
  have H3 : ∀ᵐ x ∂(Measure.pi μ), 0 < g → g ≤ JLPot.maxBid x := by
    by_cases hg0 : 0 < g
    · have hm : ∀ m : ℕ, ∀ᵐ x ∂(Measure.pi μ), ∃ k, ¬ (x k).2 ≤ g - 1 / ((m:ℝ) + 1) := by
        intro m
        have ht : g - 1 / ((m:ℝ) + 1) < g := by
          have : 0 < 1 / ((m:ℝ) + 1) := by positivity
          linarith
        have hz := BWAux.topCDF_zero μ hg0 _ ht
        obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 hz
        have hk' : μ k {p : ℝ × ℝ | p.2 ≤ g - 1 / ((m:ℝ) + 1)} = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 hk with h' | h'
          · exact h'
          · exact absurd h' (measure_ne_top _ _)
        have : ∀ᵐ p ∂(μ k), ¬ p.2 ≤ g - 1 / ((m:ℝ) + 1) := by
          rw [ae_iff]; simpa using hk'
        exact ((Measure.tendsto_eval_ae_ae (μ := μ)).eventually this).mono fun x hx => ⟨k, hx⟩
      filter_upwards [ae_all_iff.2 hm] with x hx _
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨k, hk⟩ := hx m
      push Not at hk
      have hle : (x k).2 ≤ JLPot.maxBid x := Finset.le_sup' (fun k => (x k).2) (Finset.mem_univ k)
      linarith
    · exact ae_of_all _ fun x h' => absurd h' hg0
  have H4 : ∀ j, ∀ᵐ x ∂(Measure.pi μ), g < (x j).1 → (x j).2 = g → (∀ k, (x k).2 ≤ g) →
      sel (fun k => (x k).2) j = 1 := by
    intro j
    by_cases hex : ∃ p : ℝ × ℝ, (0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧ ∀ a,
        (p.1 - a) * JLPot.winProb μ sel j a ≤ (p.1 - p.2) * JLPot.winProb μ sel j p.2) ∧
        g < p.1 ∧ p.2 = g
    · obtain ⟨p, ⟨_, _, _, hgood⟩, hgv, hpg⟩ := hex
      have hG := BWAux.type_W_ge h.sel_meas h.sel_nonneg h.sel_sum h.sel_highest j p.1 p.2
        hgood (by rw [hpg]; exact hg) (by rw [hpg]; exact hgv)
      rw [hpg] at hG
      filter_upwards [BWAux.S8b_P μ sel h.sel_meas h.sel_nonneg h.sel_sum h.sel_highest j g hg hG]
        with x hx _ h1 h2 using hx h1 h2
    · have : ∀ᵐ p ∂(μ j), ¬ (g < p.1 ∧ p.2 = g) :=
        (h.good j).mono fun p hp hc => hex ⟨p, hp, hc⟩
      exact ((Measure.tendsto_eval_ae_ae (μ := μ)).eventually this).mono
        fun x hx h1 h2 _ => absurd ⟨h1, h2⟩ hx
  have hpt : ∀ᵐ x ∂(Measure.pi μ),
      (∑ j, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) +
        (if JLPot.maxBid x ≤ g then JLPot.maxVal x else 0)) ≤ JLPot.welfare sel x := by
    filter_upwards [hTP, H2, H3, ae_all_iff.2 H4] with x hx h2 h3 h4
    exact BWAux.pointwise sel h.sel_nonneg h.sel_sum h.sel_highest g hg
      (fun j => JLPot.compCDFlt μ j 0) (fun k => JLPot.bidCDFlt μ k 0) (fun j => rfl) x hx h2
      (fun k => BWAux.bidCDFlt_nonneg μ k 0) h3 h4
  have hFi : ∀ j, Integrable (fun x : Fin (n + 1) → ℝ × ℝ =>
      if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) (Measure.pi μ) :=
    fun j => BWAux.integrable_F h j g
  have hBi := BWAux.integrable_B h g
  have hWi := BWAux.integrable_W h
  have hAj : ∀ j, ∫ p, (if g < p.2 then p.1 * JLPot.compCDF μ j p.2 else 0) ∂(μ j) ≤
      ∫ x, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0) ∂(Measure.pi μ) := by
    intro j
    obtain ⟨hTi, hEq⟩ := BWAux.fubini_j h j g hg
    rw [hEq]
    refine integral_mono_ae (BWAux.integrable_A h j g) hTi ?_
    filter_upwards [h.good j] with p hp
    obtain ⟨h0, _, hbv, hgood⟩ := hp
    by_cases hgp : g < p.2
    · simp only [if_pos hgp]
      have hlt := BWAux.type_v_gt h.sel_meas h.sel_nonneg h.sel_sum h.sel_highest j p.1 p.2
        hgood hgp hbv
      exact mul_le_mul_of_nonneg_left (BWAux.type_W_ge h.sel_meas h.sel_nonneg h.sel_sum
        h.sel_highest j p.1 p.2 hgood (hg.trans hgp.le) hlt) h0
    · simp only [if_neg hgp, le_refl]
  calc _ ≤ (∑ j, ∫ x, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0)
          ∂(Measure.pi μ)) +
        ∫ x, (if JLPot.maxBid x ≤ g then JLPot.maxVal x else 0) ∂(Measure.pi μ) :=
        add_le_add_left (Finset.sum_le_sum fun j _ => hAj j) _
    _ = ∫ x, ((∑ j, (if g < (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0)) +
          (if JLPot.maxBid x ≤ g then JLPot.maxVal x else 0)) ∂(Measure.pi μ) := by
        rw [integral_add (integrable_finsetSum _ fun j _ => hFi j) hBi,
          integral_finsetSum _ fun j _ => hFi j]
    _ ≤ _ := integral_mono_ae ((integrable_finsetSum _ fun j _ => hFi j).add hBi) hWi hpt

