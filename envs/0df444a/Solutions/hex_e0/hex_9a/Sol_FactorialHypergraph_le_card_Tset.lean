-- Prove2me | solution 1 for FactorialHypergraph.le_card_Tset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:29.908385+00:00
-- url     : https://prove2.me/submissions/5412a843-89b7-4971-b79c-33a2fa3374e8

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_5a.hex_35.Thm_FactorialHypergraph_Tset_eq_Ico
import Theorems.hex_6b.hex_5c.Thm_FactorialHypergraph_nat_div_bounds

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (L m a : ℕ) (hm : 0 < m) (ham : a < m) :
    (L : ℝ) / (m : ℝ) - 1 ≤ ((Tset L m a).card : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Tset_eq_Ico L m a hm, Nat.card_Ico]
  by_cases ha : a ≤ L
  · rw [if_pos ha]
    by_cases h0 : a = 0
    · subst h0
      rw [if_pos rfl]
      have hsimp : (L - 0) / m + 1 - 1 = L / m := by simp
      rw [hsimp]
      have hd := (nat_div_bounds L m hm).2
      linarith
    · rw [if_neg h0]
      rw [Nat.sub_zero]
      have hd := (nat_div_bounds (L - a) m hm).2
      have hcast : ((L - a : ℕ) : ℝ) = (L : ℝ) - (a : ℝ) := by
        push_cast [Nat.cast_sub ha]; ring
      have haR : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt ham
      have hstep : (L : ℝ) / (m : ℝ) - 1 ≤ ((L - a : ℕ) : ℝ) / (m : ℝ) := by
        rw [hcast, le_div_iff₀ hmR, sub_mul, div_mul_cancel₀ _ (ne_of_gt hmR)]
        linarith
      push_cast
      linarith
  · rw [if_neg ha]
    have hmL : L < m := by omega
    have hLm : (L : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmR]
      exact_mod_cast le_of_lt hmL
    have h0 : (0 : ℝ) ≤ ((0 - (if a = 0 then 1 else 0) : ℕ) : ℝ) := by positivity
    linarith
end FactorialHypergraph
