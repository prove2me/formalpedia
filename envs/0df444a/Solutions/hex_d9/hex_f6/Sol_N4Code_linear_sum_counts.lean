-- Prove2me | solution 1 for N4Code.linear_sum_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:41.554449+00:00
-- url     : https://prove2.me/submissions/514ee53b-8ad9-4f9f-b156-bc458b69c068

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_e8.hex_a2.Thm_N4Code_sum_counts_eq_n


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} (hC : IsLinear C) :
    count C 3 + count C 5 + count C 6 = n - count C 0 := by
  have hzeros : ∀ i : ℕ, i ∉ ({0, 3, 5, 6} : Finset ℕ) → count C i = 0 := by
    intro i hi
    by_contra hc
    have hpos : 0 < count C i := Nat.pos_of_ne_zero hc
    rcases Finset.card_pos.mp (by rw [← count_eq_card C i]; exact hpos) with ⟨t, ht⟩
    have hci : colVal (C t) = i := (Finset.mem_filter.mp ht).2
    rcases hC.1 t with h0 | h3 | h5 | h6
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi; omega
  have hsumAll := sum_counts_eq_n C
  have hS : ({0, 3, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by
    intro x hx
    simp at hx ⊢
    omega
  have hcomp : (∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count C i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hzeros i (Finset.mem_sdiff.mp hi).2
  have hsplit : (∑ i ∈ Finset.Icc 0 15, count C i) =
      (∑ i ∈ ({0, 3, 5, 6} : Finset ℕ), count C i) +
        ∑ i ∈ Finset.Icc 0 15 \ ({0, 3, 5, 6} : Finset ℕ), count C i := by
    rw [← Finset.sum_sdiff hS]
    rw [add_comm]
  have hsum' : (∑ i ∈ ({0, 3, 5, 6} : Finset ℕ), count C i) =
      count C 0 + (count C 3 + (count C 5 + count C 6)) := by
    simp [Finset.sum_insert]
  omega
end N4Code
