-- Prove2me | solution 1 for Casey2026.lemma7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:16:07.194607+00:00
-- url     : https://prove2.me/submissions/5319e33f-98fd-4210-bf07-8cfc81953604

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {S : Finset V} {T : Finset C}
    (h : IsCoreDeviating E W S T) :
    ∃ c ∈ T, quota E ≤ ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1) := by
  obtain ⟨hS, hcard, hlt⟩ := h
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    have := hlt i hi
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at this
  have key : (S.card : ℚ) ≤ ∑ c ∈ T, ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1) := by
    calc (S.card : ℚ) = ∑ i ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ S, ((E.approves i ∩ T).card : ℚ) / (sat E W i + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have := hlt i hi
          rw [le_div_iff₀ (by positivity)]
          unfold sat
          norm_cast
          omega
      _ = ∑ i ∈ S, ∑ c ∈ T, (if c ∈ E.approves i then (1 : ℚ) / (sat E W i + 1) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
            Finset.inter_comm]
          ring
      _ = ∑ c ∈ T, ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          rw [approversIn, Finset.sum_filter]
  by_contra hne
  push_neg at hne
  have hlt' : ∑ c ∈ T, ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1)
      < ∑ c ∈ T, quota E :=
    Finset.sum_lt_sum_of_nonempty hT hne
  rw [Finset.sum_const, nsmul_eq_mul] at hlt'
  linarith


