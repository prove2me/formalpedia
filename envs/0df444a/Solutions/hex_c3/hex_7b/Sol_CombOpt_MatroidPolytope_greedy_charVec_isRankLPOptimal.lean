-- Prove2me | solution 1 for CombOpt.MatroidPolytope.greedy_charVec_isRankLPOptimal
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:36:23.222951+00:00
-- url     : https://prove2.me/submissions/3ae8c3c2-7dfb-47a2-8fb7-8cadc9e0295c

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_20.hex_04.Def_CombOpt_MatroidPolytope_IsGreedyOutput
import Definitions.hex_50.hex_5c.Def_CombOpt_MatroidPolytope_IsRankLPOptimal
import Definitions.hex_af.hex_83.Def_OnlineCRS_Combine_indicatorVec

/-!
Informal proof.

Write `x = 1_J`. Every set `K` reachable by greedy steps is independent, has `c > 0` on all its
elements, and satisfies the invariant: for `t ≥ 0` and `e ∉ K` with `c e > t`, if
`K ∩ {c > t} + e` is independent then `K ⊆ {c > t}`. (Step `K → K + a`, `a` of maximal weight:
if `c a > t` use (M1) and the invariant for `K`; if `c a ≤ t`, the invariant for `K` makes
`K + e` independent, so `c e ≤ c a ≤ t` by maximality, a contradiction.)
At the output `J` the loop condition fails, so for `t ≥ 0` the set `J ∩ {c > t}` is a basis of
`A_t = {c > t}`, and by (M2) `r(A_t) = |J ∩ A_t| = x(A_t)`.

Feasibility: `x ≥ 0` and `x(A) = |J ∩ A| ≤ r(A)` since `J ∩ A` is independent.
Optimality: for feasible `y`, `c·y ≤ c⁺·y`, and for any `f ≥ 0` with `y(f > t) ≤ x(f > t)` for
all `t ≥ 0` we have `f·y ≤ f·x` (layer-cake: peel off `m·1_{f>0}` with `m` the least positive
value of `f`, and induct on the size of the support). Apply this to `f = c⁺`, and note
`c⁺·x = c·x` because `c > 0` on `J`.
-/

open CombOpt.MatroidPolytope

section
universe u_1

theorem lp_layer {α : Type u_1} [Fintype α] :
    ∀ (n : ℕ) (f y g : α → ℝ), (Finset.univ.filter (fun e => 0 < f e)).card = n →
      (∀ e, 0 ≤ f e) →
      (∀ t : ℝ, 0 ≤ t → ∑ e ∈ Finset.univ.filter (fun e => t < f e), y e ≤
        ∑ e ∈ Finset.univ.filter (fun e => t < f e), g e) →
      ∑ e, f e * y e ≤ ∑ e, f e * g e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f y g hn hf h
  set S := Finset.univ.filter (fun e => 0 < f e) with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have h0 : ∀ e, f e = 0 := by
      intro e
      have : e ∉ S := by simp [hSe]
      simp [hS] at this
      exact le_antisymm this (hf e)
    simp [h0]
  · set m := (S.image f).min' (hSne.image f) with hm
    have hmS : m ∈ S.image f := Finset.min'_mem _ _
    obtain ⟨e0, he0S, he0m⟩ := Finset.mem_image.1 hmS
    have hmpos : 0 < m := by
      rw [← he0m]; simpa [hS] using he0S
    have hmle : ∀ e ∈ S, m ≤ f e := fun e he => Finset.min'_le _ _ (Finset.mem_image_of_mem f he)
    set f' : α → ℝ := fun e => max (f e - m) 0 with hf'
    have hf'nn : ∀ e, 0 ≤ f' e := fun e => le_max_right _ _
    have hdec : ∀ e, f e = m * (if 0 < f e then 1 else 0) + f' e := by
      intro e
      by_cases he : 0 < f e
      · have : m ≤ f e := hmle e (by simp [hS, he])
        simp [he, hf', max_eq_left (sub_nonneg.2 this)]
      · have : f e = 0 := le_antisymm (not_lt.1 he) (hf e)
        simp [hf', this, hmpos.le]
    have hlev : ∀ t : ℝ, 0 ≤ t →
        Finset.univ.filter (fun e => t < f' e) = Finset.univ.filter (fun e => t + m < f e) := by
      intro t ht
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf', lt_max_iff]
      constructor
      · rintro (h1 | h1) <;> linarith
      · intro h1; left; linarith
    have hcard : (Finset.univ.filter (fun e => 0 < f' e)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨e0, he0S, ?_⟩
        simp [hf', he0m]
      · intro e
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, hf', lt_max_iff]
        rintro (h1 | h1) <;> linarith
    have hIH := ih _ hcard f' y g rfl hf'nn (fun t ht => by
      rw [hlev t ht]; exact h (t + m) (by linarith))
    have hsplit : ∀ z : α → ℝ, ∑ e, f e * z e = m * ∑ e ∈ S, z e + ∑ e, f' e * z e := by
      intro z
      calc ∑ e, f e * z e = ∑ e, (m * ((if 0 < f e then 1 else 0) * z e) + f' e * z e) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            linear_combination z e * hdec e
        _ = m * ∑ e ∈ S, z e + ∑ e, f' e * z e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS, Finset.sum_filter]
            simp [ite_mul]
    rw [hsplit y, hsplit g]
    have h0 := h 0 le_rfl
    have : m * ∑ e ∈ S, y e ≤ m * ∑ e ∈ S, g e := mul_le_mul_of_nonneg_left h0 hmpos.le
    linarith

theorem lp_reach {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    (c : α → ℝ) {K : Finset α} (hK : Relation.ReflTransGen (GreedyStep I c) ∅ K) :
    I K ∧ (∀ e ∈ K, 0 < c e) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ e, e ∉ K → t < c e →
        I (insert e (K.filter (fun f => t < c f))) → ∀ f ∈ K, t < c f := by
  induction hK with
  | refl => exact ⟨hI.1.1, by simp, by simp⟩
  | @tail K K' _ hstep ih =>
    obtain ⟨hIK, hpos, hinv⟩ := ih
    obtain ⟨a, haK, hca, hIa, hmax, rfl⟩ := hstep
    refine ⟨hIa, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hca
      · exact hpos e he
    · intro t ht e he hce hIe f hf
      have heK : e ∉ K := fun h => he (Finset.mem_insert_of_mem h)
      have hea : e ≠ a := fun h => he (h ▸ Finset.mem_insert_self _ _)
      by_cases hat : t < c a
      · have hsub : insert e (K.filter (fun f => t < c f)) ⊆
            insert e ((insert a K).filter (fun f => t < c f)) := by
          apply Finset.insert_subset_insert
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
          exact ⟨Or.inr hx.1, hx.2⟩
        have hall := hinv t ht e heK hce (hI.1.2 _ _ hsub hIe)
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hat
        · exact hall f hf
      · exfalso
        have hfeq : (insert a K).filter (fun f => t < c f) = K.filter (fun f => t < c f) := by
          rw [Finset.filter_insert, if_neg hat]
        rw [hfeq] at hIe
        have hall := hinv t ht e heK hce hIe
        have hKeq : K.filter (fun f => t < c f) = K := Finset.filter_true_of_mem hall
        rw [hKeq] at hIe
        have := hmax e heK (by linarith) hIe
        linarith

theorem lp_rank_le {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    (A B : Finset α) (hBA : B ⊆ A) (hB : I B)
    (hmax : ∀ e ∈ A, e ∉ B → ¬ I (insert e B)) : rank I A ≤ B.card := by
  classical
  have hBbasis : IsBasisOf I A B := by
    refine ⟨hBA, hB, fun J' hBJ hJA hJ => ?_⟩
    by_contra hne
    obtain ⟨e, heJ, heB⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hBJ, Ne.symm hne⟩)
    exact hmax e (hJA heJ) heB (hI.1.2 _ _ (Finset.insert_subset heJ hBJ) hJ)
  unfold rank
  obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_sup (A.powerset.filter I)
    ⟨∅, by simp [hI.1.1]⟩ Finset.card
  rw [hKeq]
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK
  have hKbasis : IsBasisOf I A K := by
    refine ⟨hK.1, hK.2, fun J' hKJ hJA hJ => ?_⟩
    have : J'.card ≤ K.card := by
      rw [← hKeq]
      exact Finset.le_sup (f := Finset.card) (by simp [hJA, hJ])
    exact (Finset.eq_of_subset_of_card_le hKJ this).symm
  exact (hI.2 A K B hKbasis hBbasis).le

theorem lp_sum_ind {α : Type u_1} [DecidableEq α] (J A : Finset α) :
    ∑ e ∈ A, OnlineCRS.Combine.indicatorVec J e = ((A.filter (· ∈ J)).card : ℝ) := by
  simp [OnlineCRS.Combine.indicatorVec, Finset.filter_mem_eq_inter]

theorem solution {α : Type u_1} [Fintype α] [DecidableEq α]
    (I : Finset α → Prop) (hI : IsMatroid I) (c : α → ℝ) (J : Finset α)
    (hJ : IsGreedyOutput I c J) :
    IsRankLPOptimal I c (OnlineCRS.Combine.indicatorVec J) := by
  classical
  obtain ⟨hreach, hstop⟩ := hJ
  obtain ⟨hIJ, hpos, hinv⟩ := lp_reach I hI c hreach
  set x := OnlineCRS.Combine.indicatorVec J with hx
  have hfeas : x ∈ rankPolytope I := by
    refine ⟨fun e => by simp only [hx, OnlineCRS.Combine.indicatorVec]; split_ifs <;> norm_num,
      fun A => ?_⟩
    rw [hx, lp_sum_ind]
    exact_mod_cast Finset.le_sup (f := Finset.card)
      (by simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.filter_subset _ _, hI.1.2 _ _ (fun e he => (Finset.mem_filter.1 he).2) hIJ⟩)
  refine ⟨hfeas, fun y hy => ?_⟩
  obtain ⟨hy0, hyA⟩ := hy
  set f : α → ℝ := fun e => max (c e) 0 with hf
  have hlev : ∀ t : ℝ, 0 ≤ t →
      Finset.univ.filter (fun e => t < f e) = Finset.univ.filter (fun e => t < c e) := by
    intro t ht; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, lt_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  have hkey : ∀ t : ℝ, 0 ≤ t → ∑ e ∈ Finset.univ.filter (fun e => t < f e), y e ≤
      ∑ e ∈ Finset.univ.filter (fun e => t < f e), x e := by
    intro t ht
    rw [hlev t ht]
    set A := Finset.univ.filter (fun e => t < c e)
    refine (hyA A).trans ?_
    rw [hx, lp_sum_ind]
    have hBeq : A.filter (· ∈ J) = J.filter (fun f => t < c f) := by
      ext e; simp [A, and_comm]
    rw [hBeq]
    have hmaxB : ∀ e ∈ A, e ∉ J.filter (fun f => t < c f) →
        ¬ I (insert e (J.filter (fun f => t < c f))) := by
      intro e heA heB hIe
      have hce : t < c e := by simpa [A] using heA
      have heJ : e ∉ J := fun h => heB (Finset.mem_filter.2 ⟨h, hce⟩)
      have hall := hinv t ht e heJ hce hIe
      rw [Finset.filter_true_of_mem hall] at hIe
      exact hstop ⟨e, heJ, by linarith, hIe⟩
    exact_mod_cast lp_rank_le I hI A _ (by intro e; simp [A])
      (hI.1.2 _ _ (Finset.filter_subset _ _) hIJ) hmaxB
  have h1 : ∑ e, c e * y e ≤ ∑ e, f e * y e :=
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hy0 e)
  have h2 := lp_layer _ f y x rfl (fun e => le_max_right _ _) hkey
  have h3 : ∑ e, f e * x e = ∑ e, c e * x e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hx, OnlineCRS.Combine.indicatorVec, hf]
    split_ifs with he
    · rw [max_eq_left (hpos e he).le]
    · simp
  linarith

end
