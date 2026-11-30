-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_2_positive_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:13.430135+00:00
-- url     : https://prove2.me/submissions/f99d3065-7f0f-4b87-b9d7-1610d46466c4

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

theorem solution (C : Finset ℤ) (h0 : (0 : ℤ) ∉ C) (hp : ∃ a ∈ C, 0 < a) (hn : ∃ b ∈ C, b < 0) :
    ∃ v : ℤ → ℤ, (∀ c ∈ C, 0 < v c) ∧ ∑ c ∈ C, v c * c = 0 := by
  set P := ∑ c ∈ C.filter (fun c => 0 < c), c with hP
  set N := ∑ c ∈ C.filter (fun c => c < 0), -c with hN
  have hPpos : 0 < P := by
    obtain ⟨a, ha, ha0⟩ := hp
    apply sum_pos' (fun i hi => le_of_lt (mem_filter.mp hi).2) ⟨a, mem_filter.mpr ⟨ha, ha0⟩, ha0⟩
  have hNpos : 0 < N := by
    obtain ⟨b, hb, hb0⟩ := hn
    apply sum_pos' (fun i hi => by have := (mem_filter.mp hi).2; linarith)
      ⟨b, mem_filter.mpr ⟨hb, hb0⟩, by linarith⟩
  refine ⟨fun c => if 0 < c then N else P, ?_, ?_⟩
  · intro c _; dsimp only; split_ifs <;> assumption
  · have hsplit : ∑ c ∈ C, (if 0 < c then N else P) * c =
        ∑ c ∈ C.filter (fun c => 0 < c), N * c + ∑ c ∈ C.filter (fun c => ¬ 0 < c), P * c := by
      rw [← sum_filter_add_sum_filter_not C (fun c => 0 < c)]
      congr 1
      · apply sum_congr rfl; intro c hc; rw [if_pos (mem_filter.mp hc).2]
      · apply sum_congr rfl; intro c hc; rw [if_neg (mem_filter.mp hc).2]
    have hneg : C.filter (fun c => ¬ 0 < c) = C.filter (fun c => c < 0) := by
      apply filter_congr; intro c hc
      have : c ≠ 0 := fun h => h0 (h ▸ hc)
      constructor <;> intro h <;> omega
    rw [hsplit, hneg, ← mul_sum, ← mul_sum, ← hP]
    have : ∑ c ∈ C.filter (fun c => c < 0), c = -N := by rw [hN, sum_neg_distrib, neg_neg]
    rw [this]; ring
