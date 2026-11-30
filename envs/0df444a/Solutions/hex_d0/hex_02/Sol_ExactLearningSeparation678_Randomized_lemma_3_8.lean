-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:01:56.47015+00:00
-- url     : https://prove2.me/submissions/a0f81fcd-fd0b-495a-a7d9-b4d46904d5f0

import Definitions.hex_50.hex_ba.Def_ExactLearningSeparation678_Randomized_Experiments
import Theorems.hex_08.hex_8a.Thm_ExactLearningSeparation678_Randomized_fact_3_4

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.L38

open ExactLearningSeparation678.Randomized

theorem trace_agree {X O : Type} (A : QAlgorithms.DecisionTree X Bool O) (f g : X → Bool)
    (h : ∀ q ∈ (queryTrace A g).1, f q.1 = g q.1) : queryTrace A f = queryTrace A g := by
  induction A with
  | leaf o => rfl
  | node x next ih =>
    simp only [queryTrace] at h ⊢
    have hx : f x = g x := h (x, g x) (List.mem_cons_self ..)
    rw [hx, ih (g x) (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem trace_length {X O : Type} (A : QAlgorithms.DecisionTree X Bool O) (g : X → Bool) :
    (queryTrace A g).1.length = A.queries g := by
  induction A with
  | leaf o => rfl
  | node x next ih =>
    simp only [queryTrace, List.length_cons, QAlgorithms.DecisionTree.queries, ih]
    omega

theorem prob_mono {Y : Type} [Fintype Y] (p : PMF Y) (E E' : Y → Prop) (h : ∀ y, E y → E' y) :
    probability p E ≤ probability p E' := by
  unfold probability
  apply Finset.sum_le_sum
  intro y _
  by_cases hE : E y
  · simp [hE, h y hE]
  · simp only [hE, if_false]; split_ifs <;> simp

theorem prob_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (E : β → Prop) :
    probability (p.map f) E = probability p (fun x => E (f x)) := by
  unfold probability
  have key : ∀ y, ((p.map f) y).toReal = ∑ x, if y = f x then (p x).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · intro x _; split_ifs
      · exact PMF.apply_ne_top p x
      · simp
  simp_rw [key]
  have : ∀ y, (if E y then ∑ x, (if y = f x then (p x).toReal else 0) else 0) =
      ∑ x, (if y = f x then (if E (f x) then (p x).toReal else 0) else 0) := by
    intro y
    by_cases hE : E y
    · simp only [hE, if_true]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hy : y = f x
      · subst hy; simp [hE]
      · simp [hy]
    · simp only [hE, if_false]
      symm; apply Finset.sum_eq_zero; intro x _
      by_cases hy : y = f x
      · subst hy; simp [hE]
      · simp [hy]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

end ExactLearningSeparation678.Randomized.L38

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.L38

theorem solution (m : ExactLearningSeparation678.Randomized.Size) (D : ℕ)
    (A : ExactLearningSeparation678.Randomized.Learner m) (hA : A.MakesAtMost D) :
    ExactLearningSeparation678.Randomized.realSuccess m D A ≤
      ExactLearningSeparation678.Randomized.probability
        (ExactLearningSeparation678.Randomized.lawH1 m D A)
        (ExactLearningSeparation678.Randomized.eventA m D) := by
  unfold realSuccess lawH1
  rw [prob_map]
  apply prob_mono
  rintro ⟨a, s⟩ hsucc
  by_cases hq : ∃ q ∈ (queryTrace A (oracleH1 m (a, s))).1, ∃ j b, q.1 = Sum.inr (s, j, b)
  · obtain ⟨q, hq, j, b, hqe⟩ := hq
    left
    obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.mp hq
    have hlen := trace_length A (oracleH1 m (a, s))
    have hiD : i < D := by have := hA (oracleH1 m (a, s)); omega
    refine ⟨⟨i, hiD⟩, j, b, q.2, ?_⟩
    simp only [record]
    rw [List.getElem?_eq_getElem hi, hiq, ← hqe]
  · right
    push Not at hq
    have hag : queryTrace A (concept m (a, s)) = queryTrace A (oracleH1 m (a, s)) := by
      apply trace_agree
      rintro ⟨x, ans⟩ hmem
      rcases x with ⟨x, c, z⟩ | ⟨u, j, b⟩
      · rfl
      · have hu : u ≠ s := by
          intro hus; subst hus; exact hq _ hmem j b rfl
        simp [concept, oracleH1, hu]
    have hout : (record D A (oracleH1 m (a, s))).2 = (record D A (concept m (a, s))).2 := by
      simp only [record, hag]
    change (outputParameters m (record D A (oracleH1 m (a, s))).2).2 = s
    rw [hout]
    have hspec := Classical.choose_spec (show ∃ p, concept m p = (record D A (concept m (a, s))).2.val from by
      have h := Finset.mem_image.mp (record D A (concept m (a, s))).2.property
      rcases h with ⟨p, _, hp⟩
      exact ⟨p, hp⟩)
    have hinj := (fact_3_4 m).1
    have : outputParameters m (record D A (concept m (a, s))).2 = (a, s) := by
      apply hinj
      unfold outputParameters
      rw [hspec]
      exact hsucc
    rw [this]
