-- Prove2me | solution 1 for FoundationsML.MultiClass.glivenko_cantelli_truncations_iff_levy_distance_uniform_as
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:50:13.822136+00:00
-- url     : https://prove2.me/submissions/8cebc3a0-0092-4bfd-b7d8-b277fdc630f9

import Mathlib
import Theorems.hex_37.hex_ee.Thm_FoundationsML_MultiClass_levy_distance_uniform_as_of_glivenko_cantelli
import Theorems.hex_45.hex_9f.Thm_FoundationsML_MultiClass_glivenko_cantelli_of_levy_distance_uniform_as
import Theorems.hex_af.hex_8c.Thm_FoundationsML_MultiClass_levy_distance_triangle_uniform_truncation

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT7UAux

noncomputable def empCdf {n : ℕ} (xs : Fin n → ℝ) (y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((Finset.univ.filter fun i => xs i ≤ y).card : ℝ)

noncomputable def trueCdf {S : Type} [MeasurableSpace S] (P : Measure S) (f : S → ℝ) (y : ℝ) : ℝ :=
  (P {x | f x ≤ y}).toReal

noncomputable def Lev (G H : ℝ → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}

lemma card_filter_real {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ i, if p i then (1 : ℝ) else 0 := by
  rw [card_filter]; push_cast; rfl

lemma empCdf_nonneg {n : ℕ} (xs : Fin n → ℝ) (y : ℝ) : 0 ≤ empCdf xs y :=
  mul_nonneg (by positivity) (Nat.cast_nonneg _)

lemma empCdf_le_one {n : ℕ} (xs : Fin n → ℝ) (y : ℝ) : empCdf xs y ≤ 1 := by
  unfold empCdf
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [one_div, inv_mul_le_iff₀ hn', mul_one]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

lemma empCdf_mono {n : ℕ} (xs : Fin n → ℝ) : Monotone (empCdf xs) := by
  intro y1 y2 h
  unfold empCdf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith

lemma trueCdf_nonneg {S : Type} [MeasurableSpace S] (P : Measure S) (f : S → ℝ) (y : ℝ) :
    0 ≤ trueCdf P f y := ENNReal.toReal_nonneg

lemma trueCdf_le_one {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) (y : ℝ) : trueCdf P f y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma trueCdf_mono {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) : Monotone (trueCdf P f) := by
  intro y1 y2 h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢; linarith)

lemma Lev_nonneg (G H : ℝ → ℝ) : 0 ≤ Lev G H := Real.sInf_nonneg fun _ hx => hx.1.le

lemma one_mem_set (G H : ℝ → ℝ) (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) (hH : ∀ y, 0 ≤ H y ∧ H y ≤ 1) :
    (1 : ℝ) ∈ {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε} :=
  ⟨one_pos, fun y => ⟨by linarith [(hG y).2, (hH (y + 1)).1], by linarith [(hH y).2, (hG (y + 1)).1]⟩⟩

lemma Lev_le_one (G H : ℝ → ℝ) (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) (hH : ∀ y, 0 ≤ H y ∧ H y ≤ 1) :
    Lev G H ≤ 1 := csInf_le ⟨0, fun _ hx => hx.1.le⟩ (one_mem_set G H hG hH)

lemma exists_of_Lev_lt (G H : ℝ → ℝ) (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) (hH : ∀ y, 0 ≤ H y ∧ H y ≤ 1)
    {ε : ℝ} (h : Lev G H < ε) :
    ∃ e, 0 < e ∧ e < ε ∧ ∀ y, G y ≤ H (y + e) + e ∧ H y ≤ G (y + e) + e := by
  obtain ⟨e, ⟨he0, he⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_set G H hG hH⟩ h
  exact ⟨e, he0, hlt, he⟩

lemma clip_le_iff {M x t : ℝ} (hM : 0 ≤ M) :
    max (-M) (min M x) ≤ t ↔ (M ≤ t ∨ (-M ≤ t ∧ x ≤ t)) := by
  constructor
  · intro h
    by_cases hMt : M ≤ t
    · exact Or.inl hMt
    push Not at hMt
    refine Or.inr ⟨(le_max_left _ _).trans h, ?_⟩
    rcases le_total x M with hx | hx
    · rw [min_eq_right hx] at h; exact (le_max_right _ _).trans h
    · rw [min_eq_left hx] at h; exact absurd ((le_max_right _ _).trans h) (not_le.2 hMt)
  · rintro (h | ⟨h1, h2⟩)
    · exact max_le (by linarith) ((min_le_left _ _).trans h)
    · exact max_le h1 ((min_le_right _ _).trans h2)

lemma clip_eq_of_lt {M x : ℝ} (h : |x| < M) : max (-M) (min M x) = x := by
  rw [abs_lt] at h
  rw [min_eq_right h.2.le, max_eq_right h.1.le]

lemma abs_clip_le {M x : ℝ} (hM : 0 ≤ M) : |max (-M) (min M x)| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- empirical cdf of the clipped sample is the truncation of the empirical cdf -/
lemma empCdf_clip {n : ℕ} (hn : 0 < n) (xs : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    empCdf (fun i => max (-M) (min M (xs i))) t =
      if t < -M then 0 else if t < M then empCdf xs t else 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold empCdf
  split_ifs with h1 h2
  · have : (univ.filter fun i => max (-M) (min M (xs i)) ≤ t) = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [clip_le_iff hM]; push Not; exact ⟨by linarith, fun h => absurd h (not_le.2 h1)⟩
    rw [this]; simp
  · congr 3; ext i; simp only [mem_filter, mem_univ, true_and]
    rw [clip_le_iff hM]; push Not at h1
    constructor
    · rintro (h | ⟨_, h⟩); · exact absurd h (not_le.2 h2)
      · exact h
    · intro h; exact Or.inr ⟨h1, h⟩
  · have : (univ.filter fun i => max (-M) (min M (xs i)) ≤ t) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [clip_le_iff hM]; push Not at h2; exact Or.inl h2
    rw [this]; simp only [card_univ, Fintype.card_fin]; field_simp

lemma trueCdf_clip {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    trueCdf P (fun x => max (-M) (min M (f x))) t =
      if t < -M then 0 else if t < M then trueCdf P f t else 1 := by
  unfold trueCdf
  split_ifs with h1 h2
  · have : {x | max (-M) (min M (f x)) ≤ t} = (∅ : Set S) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [clip_le_iff hM]; push Not; exact ⟨by linarith, fun h => absurd h (not_le.2 h1)⟩
    rw [this]; simp
  · congr 2; ext x; simp only [Set.mem_ofPred_eq]
    rw [clip_le_iff hM]; push Not at h1
    constructor
    · rintro (h | ⟨_, h⟩); · exact absurd h (not_le.2 h2)
      · exact h
    · intro h; exact Or.inr ⟨h1, h⟩
  · have : {x | max (-M) (min M (f x)) ≤ t} = (Set.univ : Set S) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [clip_le_iff hM]; push Not at h2; exact Or.inl h2
    rw [this]; simp

/-- uniform distance between the empirical cdfs of a sample and of its clipping -/
lemma empCdf_clip_dist {n : ℕ} (xs : Fin n → ℝ) {M : ℝ} (t : ℝ) :
    |empCdf xs t - empCdf (fun i => max (-M) (min M (xs i))) t| ≤
      (1 / (n : ℝ)) * ((univ.filter fun i => M ≤ |xs i|).card : ℝ) := by
  unfold empCdf
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [card_filter_real, card_filter_real, card_filter_real, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hx : M ≤ |xs i|
  · rw [if_pos hx]; split_ifs <;> norm_num
  · rw [if_neg hx]; simp only [clip_eq_of_lt (not_le.1 hx)]; simp

lemma trueCdf_clip_dist {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) (hf : Measurable f) {M : ℝ} (t : ℝ) :
    |trueCdf P f t - trueCdf P (fun x => max (-M) (min M (f x))) t| ≤
      (P {x | M ≤ |f x|}).toReal := by
  unfold trueCdf
  have hAB : {x | f x ≤ t} ⊆ {x | max (-M) (min M (f x)) ≤ t} ∪ {x | M ≤ |f x|} := by
    intro x hx
    by_cases h : M ≤ |f x|
    · exact Or.inr h
    · left; show max (-M) (min M (f x)) ≤ t; rw [clip_eq_of_lt (not_le.1 h)]; exact hx
  have hBA : {x | max (-M) (min M (f x)) ≤ t} ⊆ {x | f x ≤ t} ∪ {x | M ≤ |f x|} := by
    intro x hx
    by_cases h : M ≤ |f x|
    · exact Or.inr h
    · left; have hx' : max (-M) (min M (f x)) ≤ t := hx
      rw [clip_eq_of_lt (not_le.1 h)] at hx'; exact hx'
  have h1 := (measure_mono (μ := P) hAB).trans (measure_union_le _ _)
  have h2 := (measure_mono (μ := P) hBA).trans (measure_union_le _ _)
  have t1 := ENNReal.toReal_mono (by finiteness) h1
  have t2 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at t1 t2
  rw [abs_le]; constructor <;> linarith

lemma DF_emp {n : ℕ} (xs : Fin n → ℝ) :
    Monotone (empCdf xs) ∧ ∀ t, 0 ≤ empCdf xs t ∧ empCdf xs t ≤ 1 :=
  ⟨empCdf_mono xs, fun t => ⟨empCdf_nonneg xs t, empCdf_le_one xs t⟩⟩

lemma DF_true {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] (f : S → ℝ) :
    Monotone (trueCdf P f) ∧ ∀ t, 0 ≤ trueCdf P f t ∧ trueCdf P f t ≤ 1 :=
  ⟨trueCdf_mono P f, fun t => ⟨trueCdf_nonneg P f t, trueCdf_le_one P f t⟩⟩

lemma key_bound {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) (hf : Measurable f) {n : ℕ} (hn : 0 < n) (xs : Fin n → ℝ) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hL : Lev (empCdf fun i => max (-M) (min M (xs i)))
      (trueCdf P fun x => max (-M) (min M (f x))) < ε) :
    Lev (empCdf xs) (trueCdf P f) ≤ 3 * (P {x | M - 1 ≤ |f x|}).toReal + 3 * ε := by
  classical
  have hM0 : 0 ≤ M := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Gn := empCdf xs
  set Gf := trueCdf P f
  set Gnm := empCdf fun i => max (-M) (min M (xs i))
  set Gfm := trueCdf P fun x => max (-M) (min M (f x))
  have hfm : Measurable fun x => max (-M) (min M (f x)) :=
    measurable_const.max (measurable_const.min hf)
  have hT := FoundationsML.MultiClass.levy_distance_triangle_uniform_truncation
  dsimp only at hT
  obtain ⟨htri, hunif, -⟩ := hT
  have dGn := DF_emp xs
  have dGnm := DF_emp fun i => max (-M) (min M (xs i))
  have dGf := DF_true P f
  have dGfm := DF_true P fun x => max (-M) (min M (f x))
  set Q := (P {x | M - 1 ≤ |f x|}).toReal
  set pn := (1 / (n : ℝ)) * ((univ.filter fun i => M ≤ |xs i|).card : ℝ)
  -- the three pieces
  have h1 : Lev Gn Gnm ≤ pn :=
    hunif Gn Gnm dGn dGnm pn (by positivity) fun t => empCdf_clip_dist xs t
  have hq : (P {x | M ≤ |f x|}).toReal ≤ Q :=
    ENNReal.toReal_mono (by finiteness) (measure_mono fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; linarith)
  have h3 : Lev Gfm Gf ≤ Q := by
    refine (hunif Gfm Gf dGfm dGf _ ENNReal.toReal_nonneg fun t => ?_).trans hq
    rw [abs_sub_comm]; exact trueCdf_clip_dist P f hf t
  have h2 : Lev Gnm Gfm < ε := hL
  -- the empirical tail
  obtain ⟨e, he0, heε, he⟩ := exists_of_Lev_lt Gnm Gfm dGnm.2 dGfm.2 hL
  have hpn : pn ≤ Gnm (-M) + (1 - Gnm (M - ε)) := by
    simp only [pn, Gnm, empCdf]
    rw [card_filter_real, card_filter_real, card_filter_real]
    have hsum : ∑ i, (if M ≤ |xs i| then (1 : ℝ) else 0) ≤
        ∑ i, (if max (-M) (min M (xs i)) ≤ -M then (1 : ℝ) else 0) +
          (n - ∑ i, (if max (-M) (min M (xs i)) ≤ M - ε then (1 : ℝ) else 0)) := by
      have hn1 : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [hn1, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hx : M ≤ |xs i|
      · rw [if_pos hx]
        rcases le_or_gt (xs i) 0 with hneg | hpos
        · have : xs i ≤ -M := by
            have := abs_of_nonpos hneg; linarith
          have hc : max (-M) (min M (xs i)) ≤ -M := (clip_le_iff hM0).2 (Or.inr ⟨le_rfl, this⟩)
          rw [if_pos hc]; split_ifs <;> norm_num
        · have : M ≤ xs i := by rw [abs_of_pos hpos] at hx; exact hx
          have hc : ¬ max (-M) (min M (xs i)) ≤ M - ε := by
            rw [clip_le_iff hM0]; push Not; exact ⟨by linarith, fun _ => by linarith⟩
          rw [if_neg hc]; split_ifs <;> norm_num
      · rw [if_neg hx]; split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [mul_add, mul_sub, show 1 / (n : ℝ) * n = 1 by field_simp] at this
    linarith
  have hA : Gnm (-M) ≤ Q + ε := by
    have h := (he (-M)).1
    have hm := dGfm.1 (show -M + e ≤ -M + ε by linarith)
    have hP : Gfm (-M + ε) ≤ Q := by
      refine ENNReal.toReal_mono (by finiteness) (measure_mono fun x hx => ?_)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rcases (clip_le_iff hM0).1 hx with h' | ⟨_, h'⟩
      · linarith
      · have : f x ≤ 0 := by linarith
        rw [abs_of_nonpos this]; linarith
    linarith
  have hB : 1 - Gnm (M - ε) ≤ Q + ε := by
    have h := (he (M - 2 * ε)).2
    have hm := dGnm.1 (show M - 2 * ε + e ≤ M - ε by linarith)
    have hP : 1 - Gfm (M - 2 * ε) ≤ Q := by
      have hms : MeasurableSet {x | max (-M) (min M (f x)) ≤ M - 2 * ε} :=
        measurableSet_le hfm measurable_const
      have hc : 1 - Gfm (M - 2 * ε) =
          (P {x | max (-M) (min M (f x)) ≤ M - 2 * ε}ᶜ).toReal := by
        simp only [Gfm, trueCdf]
        rw [prob_compl_eq_one_sub hms, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one]
      rw [hc]
      refine ENNReal.toReal_mono (by finiteness) (measure_mono fun x hx => ?_)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
      rw [clip_le_iff hM0] at hx; push Not at hx
      have := hx.2 (by linarith)
      rw [abs_of_pos (by linarith)]; linarith
    linarith
  calc Lev Gn Gf ≤ Lev Gn Gnm + Lev Gnm Gf := htri Gn Gnm Gf dGn dGnm dGf
    _ ≤ Lev Gn Gnm + (Lev Gnm Gfm + Lev Gfm Gf) := by
        have : Lev Gnm Gf ≤ Lev Gnm Gfm + Lev Gfm Gf := htri Gnm Gfm Gf dGnm dGfm dGf
        linarith
    _ ≤ (Q + ε + (Q + ε)) + (ε + Q) := by linarith
    _ = 3 * Q + 3 * ε := by ring

end KPT7UAux

open KPT7UAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (h41 : Tendsto (fun K : ℝ => ⨆ j : ι, (P {x | K ≤ |F j x|}).toReal) atTop (𝓝 0)) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ M : ℝ, 0 < M → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, max (-M) (min M (F j (ω i))) -
          ∫ x, max (-M) (min M (F j x)) ∂P|) atTop (𝓝 0)) ↔
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) := by
  classical
  intro Lev'
  have hclipm : ∀ (M : ℝ) j, Measurable fun x => max (-M) (min M (F j x)) := fun M j =>
    measurable_const.max (measurable_const.min (hFm j))
  -- bounded above families
  have hbddL : ∀ (n : ℕ) (xs : ι → Fin n → ℝ) (g : ι → S → ℝ),
      BddAbove (Set.range fun j => Lev (empCdf (xs j)) (trueCdf P (g j))) := fun n xs g =>
    ⟨1, by rintro _ ⟨j, rfl⟩; exact Lev_le_one _ _ (DF_emp _).2 (DF_true P _).2⟩
  constructor
  · intro hGC
    have hA : ∀ m : ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n : ℕ => ⨆ j : ι,
          Lev (empCdf fun i : Fin n => max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (F j (ω i))))
            (trueCdf P fun x => max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (F j x)))) atTop (𝓝 0) := by
      intro m
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact FoundationsML.MultiClass.levy_distance_uniform_as_of_glivenko_cantelli P
        (fun j x => max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (F j x))) (hclipm _) _ hm
        (fun j x => abs_clip_le hm.le) (hGC _ hm)
    filter_upwards [ae_all_iff.2 hA] with ω hω
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (Real.iSup_nonneg fun j =>
        Lev_nonneg (empCdf fun i : Fin n => F j (ω i)) (trueCdf P (F j))), fun η hη => ?_⟩
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (h41.eventually (gt_mem_nhds (by positivity : 0 < η / 8)))
    set m : ℕ := ⌈K0⌉₊ with hm_def
    have hmK : K0 ≤ (m : ℝ) := Nat.le_ceil K0
    set M : ℝ := (m : ℝ) + 1 with hM_def
    have hM1 : 1 ≤ M := by simp only [hM_def]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hτ : (⨆ j : ι, (P {x | M - 1 ≤ |F j x|}).toReal) < η / 8 :=
      hK0 _ (by simp only [hM_def]; linarith)
    set ε : ℝ := min (1 / 2) (η / 8) with hε_def
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε2 : ε ≤ 1 / 2 := min_le_left _ _
    have hε8 : ε ≤ η / 8 := min_le_right _ _
    filter_upwards [(hω m).eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0
    have hle1 : ∀ j : ι, (P {x | M - 1 ≤ |F j x|}).toReal ≤ 1 := fun j =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hbddτ : BddAbove (Set.range fun j : ι => (P {x | M - 1 ≤ |F j x|}).toReal) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hle1 j⟩
    have hj : ∀ j, Lev (empCdf fun i : Fin n => F j (ω i)) (trueCdf P (F j)) ≤
        3 * (η / 8) + 3 * ε := by
      intro j
      have hLj : Lev (empCdf fun i : Fin n => max (-M) (min M (F j (ω i))))
          (trueCdf P fun x => max (-M) (min M (F j x))) < ε :=
        lt_of_le_of_lt (le_ciSup (hbddL n (fun j i => max (-M) (min M (F j (ω i))))
          (fun j x => max (-M) (min M (F j x)))) j) hn
      refine (key_bound P (F j) (hFm j) hn0 (fun i => F j (ω i)) hM1 hε hε2 hLj).trans ?_
      have := le_ciSup hbddτ j
      linarith
    have hsup : (⨆ j : ι, Lev (empCdf fun i : Fin n => F j (ω i)) (trueCdf P (F j))) ≤
        3 * (η / 8) + 3 * ε := ciSup_le hj
    exact lt_of_le_of_lt hsup (by linarith)
  · intro hL M hM
    have hLM : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n : ℕ => ⨆ j : ι,
          Lev (empCdf fun i : Fin n => max (-M) (min M (F j (ω i))))
            (trueCdf P fun x => max (-M) (min M (F j x)))) atTop (𝓝 0) := by
      filter_upwards [hL] with ω hω
      have hT := FoundationsML.MultiClass.levy_distance_triangle_uniform_truncation
      dsimp only at hT
      obtain ⟨-, -, htr⟩ := hT
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
        (Eventually.of_forall fun n => Real.iSup_nonneg fun j => Lev_nonneg _ _) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn0
      refine ciSup_le fun j => ?_
      have e1 : (empCdf fun i : Fin n => max (-M) (min M (F j (ω i)))) =
          fun t => if t < -M then 0 else if t < M then empCdf (fun i : Fin n => F j (ω i)) t else 1 :=
        funext fun t => empCdf_clip hn0 _ hM.le t
      have e2 : (trueCdf P fun x => max (-M) (min M (F j x))) =
          fun t => if t < -M then 0 else if t < M then trueCdf P (F j) t else 1 :=
        funext fun t => trueCdf_clip P (F j) hM.le t
      rw [e1, e2]
      refine (htr _ _ (DF_emp _) (DF_true P _) M hM.le).trans ?_
      exact le_ciSup (hbddL n (fun j i => F j (ω i)) F) j
    have hB := FoundationsML.MultiClass.glivenko_cantelli_of_levy_distance_uniform_as P
      (fun j x => max (-M) (min M (F j x))) (hclipm M) M hM (fun j x => abs_clip_le hM.le)
    exact hB.2 hLM
