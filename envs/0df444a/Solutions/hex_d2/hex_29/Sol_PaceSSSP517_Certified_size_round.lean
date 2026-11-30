-- Prove2me | solution 1 for PaceSSSP517.Certified.size_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:21:37.707082+00:00
-- url     : https://prove2.me/submissions/c4ff6469-e8c0-4d0c-875c-22ed060ecc60

import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem xxs_prob_cons {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (e : Edge n)
    (es : List (Edge n)) (S : Set (Finset (Edge n))) :
    probability (sampleEdges p hp (e :: es)) S =
      (p e : ℝ≥0∞) * probability (sampleEdges p hp es) ((fun F => insert e F) ⁻¹' S) +
      ((1 - p e : ℝ≥0) : ℝ≥0∞) * probability (sampleEdges p hp es) S := by
  unfold probability
  rw [sampleEdges, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, cond_true, cond_false, PMF.toOuterMeasure_map_apply,
    if_true]
  rfl
theorem xxs_support {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n)) :
    ∀ F ∈ (sampleEdges p hp l).support, F ⊆ l.toFinset ∧
      (∀ e ∈ l, p e = 1 → e ∈ F) ∧ (∀ e ∈ l, p e = 0 → e ∉ F) := by
  induction l with
  | nil =>
    intro F hF
    simp only [sampleEdges, PMF.support_pure, Set.mem_singleton_iff] at hF
    subst hF; simp
  | cons e es ih =>
    intro F hF
    rw [sampleEdges, PMF.mem_support_bind_iff] at hF
    obtain ⟨b, hb, hF⟩ := hF
    rw [PMF.mem_support_map_iff] at hF
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨h1, h2, h3⟩ := ih F' hF'
    rw [PMF.support_bernoulli] at hb
    cases b with
    | true =>
      simp only [Set.mem_setOf_eq, cond_true] at hb
      simp only [if_true]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp
        · simp [List.mem_toFinset.1 (h1 hx)]
      · intro x hx _
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h2 x hx ‹_›)
      · intro x hx hx0
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hx0 hb
        · intro hm
          rcases Finset.mem_insert.1 hm with rfl | hm
          · exact hb hx0
          · exact h3 x hx hx0 hm
    | false =>
      simp only [Set.mem_setOf_eq, cond_false] at hb
      simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp [List.mem_toFinset.1 (h1 hx)]
      · intro x hx hx1
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hx1 hb
        · exact h2 x hx hx1
      · intro x hx hx0
        rcases List.mem_cons.1 hx with rfl | hx
        · intro hm
          have := List.mem_toFinset.1 (h1 hm)
          exact h3 x this hx0 hm
        · exact h3 x hx hx0
theorem xxs_mono {α : Type*} (μ : PMF α) {S T : Set α} (h : S ⊆ T) :
    probability μ S ≤ probability μ T := by
  unfold probability; exact MeasureTheory.measure_mono h
theorem xxs_pe_add {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (e : Edge n) :
    (p e : ℝ≥0∞) + ((1 - p e : ℝ≥0) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (hp e), ENNReal.coe_one]
theorem xxs_one_sub_le {n : ℕ} (p : Edge n → ℝ≥0) (e : Edge n) (x : ℝ)
    (hx : min 1 x ≤ (p e : ℝ)) :
    ((1 - p e : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-x)) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [NNReal.coe_sub_def]
  rcases le_total 1 x with h | h
  · rw [min_eq_left h] at hx
    have : (1 : ℝ) - (p e : ℝ) ≤ 0 := by linarith
    have h0 : max ((1 : ℝ) - p e) 0 = 0 := max_eq_right this
    simp only [NNReal.coe_one]
    rw [h0]; exact (Real.exp_pos _).le
  · rw [min_eq_right h] at hx
    simp only [NNReal.coe_one]
    refine max_le ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (-x)
    linarith
theorem xxs_avoid_prod {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (x : Edge n → ℝ)
    (l : List (Edge n)) (hl : l.Nodup) :
    ∀ B : Finset (Edge n), B ⊆ l.toFinset → (∀ e ∈ B, min 1 (x e) ≤ (p e : ℝ)) →
    probability (sampleEdges p hp l) {F | ∀ e ∈ B, e ∉ F} ≤
      ∏ e ∈ B, ENNReal.ofReal (Real.exp (-x e)) := by
  induction l with
  | nil =>
    intro B hB _
    have : B = ∅ := by
      apply Finset.subset_empty.1; simpa using hB
    subst this; simp only [Finset.prod_empty]; unfold probability; exact le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (fun F _ => by simp))
  | cons e es ih =>
    intro B hB hx
    have hes : es.Nodup := (List.nodup_cons.1 hl).2
    have hne : e ∉ es := (List.nodup_cons.1 hl).1
    rw [xxs_prob_cons]
    by_cases heB : e ∈ B
    · have h1 : ((fun F => insert e F) ⁻¹' {F : Finset (Edge n) | ∀ e' ∈ B, e' ∉ F}) = ∅ := by
        ext F; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_not]
        exact ⟨e, heB, Finset.mem_insert_self _ _⟩
      rw [h1]
      have hB' : B.erase e ⊆ es.toFinset := by
        intro y hy
        have hyB := Finset.mem_of_mem_erase hy
        have hye := Finset.ne_of_mem_erase hy
        have := hB hyB
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd h hye
        · exact List.mem_toFinset.2 h
      have ih' := ih hes (B.erase e) hB' (fun y hy => hx y (Finset.mem_of_mem_erase hy))
      have hmono : probability (sampleEdges p hp es) {F | ∀ e' ∈ B, e' ∉ F} ≤
          probability (sampleEdges p hp es) {F | ∀ e' ∈ B.erase e, e' ∉ F} :=
        xxs_mono _ (fun F hF y hy => hF y (Finset.mem_of_mem_erase hy))
      unfold probability at *
      simp only [MeasureTheory.measure_empty, mul_zero, zero_add]
      rw [← Finset.mul_prod_erase B _ heB]
      exact mul_le_mul' (xxs_one_sub_le p e (x e) (hx e heB)) (hmono.trans ih')
    · have hB' : B ⊆ es.toFinset := by
        intro y hy
        have := hB hy
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd (h ▸ hy) heB
        · exact List.mem_toFinset.2 h
      have ih' := ih hes B hB' hx
      have hsub : ((fun F => insert e F) ⁻¹' {F : Finset (Edge n) | ∀ e' ∈ B, e' ∉ F}) ⊆
          {F | ∀ e' ∈ B, e' ∉ F} := by
        intro F hF y hy hyF
        exact hF y hy (Finset.mem_insert_of_mem hyF)
      calc _ ≤ (p e : ℝ≥0∞) * ∏ e ∈ B, ENNReal.ofReal (Real.exp (-x e)) +
            ((1 - p e : ℝ≥0) : ℝ≥0∞) * ∏ e ∈ B, ENNReal.ofReal (Real.exp (-x e)) := by
            gcongr
            · exact (xxs_mono _ hsub).trans ih'
        _ = _ := by rw [← add_mul, xxs_pe_add p hp e, one_mul]
theorem xxs_avoid {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n))
    (hl : l.Nodup) (B : Finset (Edge n)) (hB : B ⊆ l.toFinset) (x : Edge n → ℝ)
    (hx : ∀ e ∈ B, min 1 (x e) ≤ (p e : ℝ)) :
    probability (sampleEdges p hp l) {F | ∀ e ∈ B, e ∉ F} ≤
      ENNReal.ofReal (Real.exp (-∑ e ∈ B, x e)) := by
  refine (xxs_avoid_prod p hp x l hl B hB hx).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]
theorem xxs_le_one {α : Type*} (μ : PMF α) (S : Set α) : probability μ S ≤ 1 := by
  unfold probability
  calc μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
theorem xxs_tail_aux {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n)) :
    ∀ c : ℝ, probability (sampleEdges p hp l) {F | c ≤ (F.card : ℝ)} ≤
      ENNReal.ofReal ((l.map (fun e => 1 + (p e : ℝ))).prod / (2 : ℝ) ^ c) := by
  induction l with
  | nil =>
    intro c
    simp only [List.map_nil, List.prod_nil]
    by_cases hc : c ≤ 0
    · refine (xxs_le_one _ _).trans ?_
      rw [ENNReal.one_le_ofReal, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hc
    · have : probability (sampleEdges p hp []) {F | c ≤ (F.card : ℝ)} = 0 := by
        unfold probability
        rw [sampleEdges, PMF.toOuterMeasure_pure_apply, if_neg]
        simp only [Set.mem_setOf_eq, Finset.card_empty, Nat.cast_zero]; linarith
      rw [this]; exact bot_le
  | cons e es ih =>
    intro c
    rw [xxs_prob_cons]
    set X := (es.map (fun e => 1 + (p e : ℝ))).prod with hX
    have hX0 : 0 ≤ X := by
      rw [hX]; apply List.prod_nonneg
      intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; positivity
    have hsub : ((fun F => insert e F) ⁻¹' {F : Finset (Edge n) | c ≤ (F.card : ℝ)}) ⊆
        {F | c - 1 ≤ (F.card : ℝ)} := by
      intro F hF
      simp only [Set.mem_preimage, Set.mem_setOf_eq] at hF ⊢
      have := Finset.card_insert_le e F
      have : ((insert e F).card : ℝ) ≤ F.card + 1 := by exact_mod_cast this
      linarith
    have h1 := (xxs_mono (sampleEdges p hp es) hsub).trans (ih (c - 1))
    have h2 := ih c
    have hpe : ((p e : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (p e : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    have hqe : ((1 - p e : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p e : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (hp e), NNReal.coe_one]
    have hp1 : (p e : ℝ) ≤ 1 := by exact_mod_cast hp e
    have hp0 : (0 : ℝ) ≤ p e := (p e).2
    calc _ ≤ ENNReal.ofReal (p e : ℝ) * ENNReal.ofReal (X / (2:ℝ) ^ (c - 1)) +
          ENNReal.ofReal (1 - (p e : ℝ)) * ENNReal.ofReal (X / (2:ℝ) ^ c) := by
          rw [← hpe, ← hqe]; gcongr
      _ = ENNReal.ofReal ((p e : ℝ) * (X / (2:ℝ) ^ (c - 1)) + (1 - (p e : ℝ)) * (X / (2:ℝ) ^ c)) := by
          rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (by have : 0 ≤ 1 - (p e : ℝ) := by linarith
                                                     positivity)]
      _ = _ := by
          congr 1
          simp only [List.map_cons, List.prod_cons]
          rw [← hX, Real.rpow_sub (by norm_num), Real.rpow_one]
          have : (0:ℝ) < 2 ^ c := by positivity
          field_simp
          ring
theorem xxs_prod_le_exp {n : ℕ} (p : Edge n → ℝ≥0) (l : List (Edge n)) :
    (l.map (fun e => 1 + (p e : ℝ))).prod ≤ Real.exp ((l.map (fun e => (p e : ℝ))).sum) := by
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    have h0 : 0 ≤ (es.map (fun e => 1 + (p e : ℝ))).prod := by
      apply List.prod_nonneg
      intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; positivity
    have : 1 + (p e : ℝ) ≤ Real.exp (p e) := by
      have := Real.add_one_le_exp (p e : ℝ); linarith
    exact mul_le_mul this ih h0 (Real.exp_pos _).le
theorem xxs_size_tail {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n))
    (hl : l.Nodup) (s : ℝ) (hs : 0 ≤ s) (hsum : ∑ e ∈ l.toFinset, (p e : ℝ) ≤ s) :
    probability (sampleEdges p hp l) {F | 2 * s < (F.card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-s / 3)) := by
  have hsub : {F : Finset (Edge n) | 2 * s < (F.card : ℝ)} ⊆ {F | 2 * s ≤ (F.card : ℝ)} :=
    fun F hF => by simp only [Set.mem_setOf_eq] at hF ⊢; exact le_of_lt hF
  refine (xxs_mono _ hsub).trans
    ((xxs_tail_aux p hp l (2 * s)).trans (ENNReal.ofReal_le_ofReal ?_))
  have hsum' : (l.map (fun e => (p e : ℝ))).sum ≤ s := by
    rw [← List.sum_toFinset _ hl]; exact hsum
  have hpow : (2:ℝ) ^ (2 * s) = Real.exp (2 * s * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [hpow, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine (xxs_prod_le_exp p l).trans (Real.exp_le_exp.2 ?_)
  have := Real.log_two_gt_d9
  nlinarith
theorem xxs_budget_nonneg (n k : ℕ) (ε : ℝ) (hp : Parameters n k ε) : 0 ≤ budget n k ε := by
  obtain ⟨_, hε, _, _, _⟩ := hp
  unfold budget
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  positivity
theorem xxs_size_round (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n) (hparams : Parameters n k ε) (a : State n) (ha : PreHistory G H s₀ k ε a) :
    probability (sampleLaw G a) {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-budget n k ε / 3)) := by
  have hb := xxs_budget_nonneg n k ε hparams
  obtain ⟨Fs, _, rfl, _⟩ := ha
  have hts := traj_structure2 G H s₀ k ε Fs
  dsimp only at hts
  obtain ⟨-, -, -, -, -, -, hrate1, hrate2, hw, -, hQ⟩ := hts
  set a := trajectory G H s₀ k ε Fs with ha
  rcases G.edges.eq_empty_or_nonempty with hE | hE
  · have : {F : Finset (Edge n) | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)} = ∅ := by
      ext F; simp only [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero,
        Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]; linarith
    rw [this]; unfold probability; simp
  obtain ⟨hQpos, hQsum⟩ := hQ hE
  have hr0 : 0 ≤ a.rate := le_trans (by linarith) (hrate1 hb)
  have hsub : {F : Finset (Edge n) | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)} ⊆
      {F | 2 * budget n k ε < (F.card : ℝ)} := by
    intro F hF
    simp only [Set.mem_setOf_eq] at hF ⊢
    have : ((F ∩ G.edges).card : ℝ) ≤ F.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith
  refine (xxs_mono _ hsub).trans ?_
  unfold sampleLaw
  apply xxs_size_tail _ _ _ (Finset.nodup_toList _) _ hb
  rw [Finset.toList_toFinset]
  calc ∑ e ∈ G.edges, ((inclusion G a e : ℝ≥0) : ℝ)
      ≤ ∑ e ∈ G.edges, a.rate * edgeWeight G a e / a.Q := by
        apply Finset.sum_le_sum
        intro e _
        change max 0 (min 1 (a.rate * edgeWeight G a e / a.Q)) ≤ _
        have : 0 ≤ a.rate * edgeWeight G a e / a.Q := by
          have := hw e; positivity
        exact max_le this (min_le_right _ _)
    _ = a.rate / a.Q * ∑ e ∈ G.edges, edgeWeight G a e := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
    _ = a.rate := by rw [← hQsum]; field_simp
    _ ≤ budget n k ε := hrate2
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (a : State n) (ha : PreHistory G H s₀ k ε a) :
    probability (sampleLaw G a) {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-budget n k ε / 3)) :=
  xxs_size_round n k ε G H s₀ hparams a ha
