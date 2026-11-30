-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.stopping_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:04.813533+00:00
-- url     : https://prove2.me/submissions/5aec8473-aa9b-4062-9253-bac809831b17

import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace SStruct

variable {Ω : Type*} [MeasurableSpace Ω]

lemma stock_nonneg (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (s : ℝ≥0) (ω : Ω) : 0 ≤ M.stock x s ω := by
  unfold Model.stock; positivity

lemma integrand_bounds (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (τ : Ω → ℝ≥0) (ω : Ω) :
    0 ≤ Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ∧
    Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω) ≤ M.K := by
  have hK := M.K_pos
  have hs := stock_nonneg M hx (τ ω) ω
  have he : Real.exp (-M.r * τ ω) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := M.r_pos; have : (0:ℝ) ≤ τ ω := (τ ω).2; nlinarith
  have hp0 : 0 ≤ M.payoff (M.stock x (τ ω) ω) := le_max_right _ _
  have hpK : M.payoff (M.stock x (τ ω) ω) ≤ M.K := max_le (by linarith) hK.le
  refine ⟨mul_nonneg (Real.exp_pos _).le hp0, ?_⟩
  calc _ ≤ 1 * M.K := mul_le_mul he hpK hp0 zero_le_one
    _ = M.K := one_mul _

lemma reward_le_K (M : Model Ω) {x : ℝ} (hx : 0 ≤ x) (τ : Ω → ℝ≥0) : M.reward x τ ≤ M.K := by
  have := M.probability
  unfold Model.reward
  have := norm_integral_le_of_norm_le_const (μ := M.P)
    (f := fun ω => Real.exp (-M.r * τ ω) * M.payoff (M.stock x (τ ω) ω)) (C := M.K)
    (Eventually.of_forall fun ω => by
      have := integrand_bounds M hx τ ω
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this
  exact (le_abs_self _).trans this

lemma zero_adm (M : Model Ω) (t : ℝ) : M.Admissible t (fun _ => 0) :=
  ⟨by simpa using isStoppingTime_const M.filtration (0 : ℝ≥0), fun _ => bot_le⟩

lemma reward_zero (M : Model Ω) (x : ℝ) : M.reward x (fun _ => 0) = M.payoff x := by
  have := M.probability
  unfold Model.reward
  have h0 := M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [integral_eq_const]
  filter_upwards [h0] with ω hω
  simp [Model.stock, hω]

lemma payoff_zero (M : Model Ω) : M.payoff 0 = M.K := by
  unfold Model.payoff; simp [M.K_pos.le]

lemma value_zero (M : Model Ω) (t : ℝ) : M.value t 0 = M.K := by
  have hne : {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward 0 τ}.Nonempty :=
    ⟨_, _, zero_adm M t, rfl⟩
  have hbdd : BddAbove {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward 0 τ} :=
    ⟨M.K, by rintro v ⟨τ, -, rfl⟩; exact reward_le_K M le_rfl τ⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro v ⟨τ, -, rfl⟩; exact reward_le_K M le_rfl τ)
  · have := le_csSup hbdd ⟨_, zero_adm M t, rfl⟩
    rw [reward_zero, payoff_zero] at this
    exact this

lemma payoff_of_le (M : Model Ω) {x : ℝ} (hx : x ≤ M.K) : M.payoff x = M.K - x := by
  unfold Model.payoff; exact max_eq_left (by linarith)

lemma payoff_lip (M : Model Ω) (x y : ℝ) : |M.payoff x - M.payoff y| ≤ |x - y| := by
  unfold Model.payoff
  have := abs_max_sub_max_le_abs (M.K - x) (M.K - y) 0
  have h2 : |(M.K - x) - (M.K - y)| = |x - y| := by
    rw [show (M.K - x) - (M.K - y) = -(x - y) by ring, abs_neg]
  linarith

lemma zero_mem (M : Model Ω) (t : ℝ) :
    (0:ℝ) ∈ {x | x ∈ Set.Icc 0 M.K ∧ M.value t x = M.payoff x} :=
  ⟨⟨le_rfl, M.K_pos.le⟩, by rw [value_zero, payoff_zero]⟩

lemma S_bdd (M : Model Ω) (t : ℝ) :
    BddAbove {x | x ∈ Set.Icc 0 M.K ∧ M.value t x = M.payoff x} :=
  ⟨M.K, fun _ hx => hx.1.2⟩

lemma b_nonneg (M : Model Ω) (t : ℝ) : 0 ≤ M.boundary t :=
  le_csSup (S_bdd M t) (zero_mem M t)

lemma b_le_K (M : Model Ω) (t : ℝ) : M.boundary t ≤ M.K :=
  csSup_le ⟨0, zero_mem M t⟩ fun _ hx => hx.1.2

lemma b_mono (M : Model Ω) : Monotone M.boundary := by
  intro t t' htt
  have vb := value_basic M
  apply csSup_le_csSup (S_bdd M t') ⟨0, zero_mem M t⟩
  rintro x ⟨hx, hv⟩
  refine ⟨hx, ?_⟩
  rcases hx.1.eq_or_lt with h0 | h0
  · subst h0; rw [value_zero, payoff_zero]
  · exact le_antisymm ((vb.2.2.2.1 t t' x htt h0).trans hv.le) (vb.1 t' x h0)

lemma b_of_ge (M : Model Ω) {t : ℝ} (ht : M.T ≤ t) : M.boundary t = M.K := by
  have vb := value_basic M
  unfold Model.boundary
  have : {x | x ∈ Set.Icc 0 M.K ∧ M.value t x = M.payoff x} = Set.Icc 0 M.K := by
    ext x
    refine ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0; rw [value_zero, payoff_zero]
    · exact vb.2.2.1 t x ht h0
  rw [this, csSup_Icc M.K_pos.le]

lemma b_mem (M : Model Ω) (t : ℝ) :
    M.boundary t ∈ {x | x ∈ Set.Icc 0 M.K ∧ M.value t x = M.payoff x} := by
  have vb := value_basic M
  refine ⟨⟨b_nonneg M t, b_le_K M t⟩, ?_⟩
  set b := M.boundary t with hb
  rcases (b_nonneg M t).eq_or_lt with h0 | h0
  · have : b = 0 := by rw [hb]; exact h0.symm
    rw [this, value_zero, payoff_zero]
  by_contra hne
  have hδ : 0 < |M.value t b - M.payoff b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ := |M.value t b - M.payoff b|
  set ε := min b (δ / 4)
  have hε : 0 < ε := lt_min h0 (by linarith)
  obtain ⟨x, ⟨hxI, hxv⟩, hxlt⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem M t⟩
    (show b - ε < b by linarith)
  have hxb : x ≤ b := le_csSup (S_bdd M t) ⟨hxI, hxv⟩
  have hx0 : 0 < x := by have := min_le_left b (δ / 4); linarith
  have h1 := vb.2.2.2.2.2.1 t b x h0 hx0
  have h2 := payoff_lip M x b
  have h3 : |b - x| = b - x := abs_of_nonneg (by linarith)
  have h4 : |x - b| = b - x := by rw [abs_sub_comm]; exact h3
  have h5 : δ ≤ |M.value t b - M.value t x| + |M.payoff x - M.payoff b| := by
    have : M.value t b - M.payoff b = (M.value t b - M.value t x) + (M.payoff x - M.payoff b) := by
      rw [hxv]; ring
    rw [show δ = |M.value t b - M.payoff b| from rfl, this]; exact abs_add_le _ _
  have := min_le_right b (δ / 4)
  linarith

lemma b_lt_K (M : Model Ω) {t : ℝ} (ht : t < M.T) : M.boundary t < M.K := by
  have vb := value_basic M
  rcases (b_le_K M t).lt_or_eq with h | h
  · exact h
  · have hm := (b_mem M t).2
    rw [h] at hm
    have := vb.2.2.2.2.2.2.2 t M.K ht M.K_pos
    rw [hm] at this
    unfold Model.payoff at this; simp at this

lemma stop_iff (M : Model Ω) {t : ℝ} (ht : t < M.T) {x : ℝ} (hx : 0 < x) :
    M.value t x = M.payoff x ↔ x ≤ M.boundary t := by
  have vb := value_basic M
  constructor
  · intro hv
    by_cases hxK : x ≤ M.K
    · exact le_csSup (S_bdd M t) ⟨⟨hx.le, hxK⟩, hv⟩
    · exfalso
      have := vb.2.2.2.2.2.2.2 t x ht hx
      rw [hv] at this; unfold Model.payoff at this
      rw [max_eq_right (by linarith)] at this; exact lt_irrefl _ this
  · intro hxb
    set c := M.boundary t with hc
    have hcm := b_mem M t
    have hcK : c ≤ M.K := hcm.1.2
    have hcv : M.value t c = M.K - c := by rw [hcm.2, payoff_of_le M hcK]
    rcases hxb.eq_or_lt with hxc | hxc
    · rw [hxc]; exact hcm.2
    apply le_antisymm _ (vb.1 t x hx)
    by_contra hgt
    push Not at hgt
    set d := M.value t x - M.payoff x with hd
    have hdpos : 0 < d := by linarith
    set y := min (x / 2) (d / 2) with hy
    have hy0 : 0 < y := lt_min (by linarith) (by linarith)
    have hyx : y < x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hyd : y ≤ d / 2 := min_le_right _ _
    have hxK : x ≤ M.K := by linarith
    have hcy : 0 < c - y := by linarith
    set a := (c - x) / (c - y) with ha
    set e := (x - y) / (c - y) with he
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hcy.le
    have he0 : 0 ≤ e := div_nonneg (by linarith) hcy.le
    have hae : a + e = 1 := by rw [ha, he, ← add_div]; field_simp; ring
    have hcomb : a * y + e * c = x := by rw [ha, he]; field_simp; ring
    have ha1 : a ≤ 1 := by linarith
    have hconv := (vb.2.2.2.2.1 t).2 (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < c))
      ha0 he0 hae
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    have hVy := vb.2.1 t y hy0
    have h1 : a * M.value t y ≤ a * M.K := mul_le_mul_of_nonneg_left hVy ha0
    have h2 : a * y ≤ y := by nlinarith
    have hGx := payoff_of_le M hxK
    rw [hcv] at hconv
    -- V x ≤ a K + e (K - c) = K - (x - a y) ≤ K - x + y
    have : M.value t x ≤ M.K - x + y := by nlinarith
    linarith

lemma right_cont (M : Model Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 M.T) :
    ContinuousWithinAt M.boundary (Set.Ici t) t := by
  have vb := value_basic M
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases ht.2.eq_or_lt with htT | htT
  · refine ⟨1, one_pos, fun {s} hs _ => ?_⟩
    have hs' : M.T ≤ s := by rw [← htT]; exact hs
    rw [b_of_ge M hs', b_of_ge M (le_of_eq htT.symm), dist_self]; exact hε
  · set y := M.boundary t + ε / 2 with hy
    by_cases hyK : M.K < y
    · refine ⟨1, one_pos, fun {s} hs _ => ?_⟩
      have h1 := b_mono M hs
      have h2 := b_le_K M s
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    · push Not at hyK
      have hy0 : 0 < y := by have := b_nonneg M t; linarith
      have hny : ¬ (y ≤ M.boundary t) := by linarith
      have hVy : M.payoff y < M.value t y := by
        rcases (vb.1 t y hy0).lt_or_eq with h | h
        · exact h
        · exact absurd ((stop_iff M htT hy0).mp h.symm) hny
      set d := M.value t y - M.payoff y
      have hd : 0 < d := by linarith
      have hJ : ContinuousOn (fun p : ℝ × ℝ => M.value p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) :=
        vb.2.2.2.2.2.2.1
      have hf : ContinuousOn (fun s : ℝ => (s, y)) (Set.Icc 0 M.T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hcont : ContinuousOn (fun s => M.value s y) (Set.Icc 0 M.T) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => M.value p.1 p.2) (f := fun s : ℝ => (s, y))
          hJ hf (fun s hs => ⟨hs, Set.mem_Ioi.mpr hy0⟩)
      have hcw := hcont t ht
      rw [Metric.continuousWithinAt_iff] at hcw
      obtain ⟨δ, hδ, hδ'⟩ := hcw d hd
      refine ⟨min δ (M.T - t), lt_min hδ (by linarith), fun {s} hs hds => ?_⟩
      have hts : t ≤ s := hs
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hds
      have hsT : s < M.T := by have := min_le_right δ (M.T - t); linarith
      have hsI : s ∈ Set.Icc 0 M.T := ⟨le_trans ht.1 hts, hsT.le⟩
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have := min_le_left δ (M.T - t); linarith
      have h1 := hδ' hsI hdist
      rw [Real.dist_eq] at h1
      have hgt : M.payoff y < M.value s y := by
        have := neg_abs_le (M.value s y - M.value t y); linarith
      have hbs : M.boundary s < y := by
        by_contra hc; push Not at hc
        have := (stop_iff M hsT hy0).mpr hc
        linarith
      have := b_mono M hts
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

end SStruct

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    Monotone M.boundary ∧ M.boundary M.T = M.K ∧
    (∀ t ∈ Set.Ico 0 M.T, 0 ≤ M.boundary t ∧ M.boundary t < M.K) ∧
    (∀ t ∈ Set.Ico 0 M.T, ∀ x : ℝ, 0 < x →
      (M.value t x = M.payoff x ↔ x ≤ M.boundary t)) ∧
    (∀ t ∈ Set.Icc 0 M.T, ContinuousWithinAt M.boundary (Set.Ici t) t) :=
  ⟨SStruct.b_mono M, SStruct.b_of_ge M le_rfl,
    fun t ht => ⟨SStruct.b_nonneg M t, SStruct.b_lt_K M ht.2⟩,
    fun _ ht _ hx => SStruct.stop_iff M ht.2 hx,
    fun _ ht => SStruct.right_cont M ht⟩
