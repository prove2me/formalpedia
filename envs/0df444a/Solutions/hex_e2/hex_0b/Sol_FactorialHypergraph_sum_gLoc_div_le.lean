-- Prove2me | solution 1 for FactorialHypergraph.sum_gLoc_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:36:38.222405+00:00
-- url     : https://prove2.me/submissions/9fa22e19-121d-4a8d-a388-fd82e6b1f3e2

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_89.hex_78.Thm_FactorialHypergraph_gLoc_div_le
import Theorems.hex_16.hex_a8.Thm_FactorialHypergraph_sum_inv_sq_primes_le
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1)
      ≤ 2 * (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p) + 10 := by
  have hterm : ∀ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1)
      ≤ (if p % 5 = 1 ∨ p % 5 = 4 then 2 / (p : ℝ) else 0) + 9 / (p : ℝ) ^ 2
        + (if p = 5 then (1 : ℝ) / 4 else 0) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hpp : p.Prime := hp.2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    by_cases hchi : p % 5 = 1 ∨ p % 5 = 4
    · have hne5 : p ≠ 5 := by rintro rfl; omega
      rw [if_pos hchi, if_neg hne5]
      have := gLoc_div_le hpp hchi
      linarith
    · rw [if_neg hchi]
      by_cases h5 : p = 5
      · subst h5
        rw [if_pos rfl]
        have hg : gLoc 5 = 1 := by norm_num [gLoc]
        rw [hg]
        norm_num
      · rw [if_neg h5]
        have hg : gLoc p = 0 := by simp [gLoc, hchi, h5]
        rw [hg]
        have : (0 : ℝ) ≤ 9 / (p : ℝ) ^ 2 := by positivity
        simp only [zero_div]
        linarith
  calc ∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1)
      ≤ ∑ p ∈ Nat.primesBelow (N + 1), ((if p % 5 = 1 ∨ p % 5 = 4 then 2 / (p : ℝ) else 0)
          + 9 / (p : ℝ) ^ 2 + (if p = 5 then (1 : ℝ) / 4 else 0)) := Finset.sum_le_sum hterm
    _ = (∑ p ∈ Nat.primesBelow (N + 1), (if p % 5 = 1 ∨ p % 5 = 4 then 2 / (p : ℝ) else 0))
        + 9 * (∑ p ∈ Nat.primesBelow (N + 1), 1 / (p : ℝ) ^ 2)
        + (∑ p ∈ Nat.primesBelow (N + 1), (if p = 5 then (1 : ℝ) / 4 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ 2 * (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p) + 10 := by
        have h1 : (∑ p ∈ Nat.primesBelow (N + 1),
              (if p % 5 = 1 ∨ p % 5 = 4 then 2 / (p : ℝ) else 0))
            = 2 * (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_nbij' (fun p => p) (fun p => p) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hp.1.2.one_lt.le, by omega⟩, hp.1.2, (chi5_eq_one_iff p).mpr hp.2⟩
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp
            simp only [Finset.mem_filter, Nat.mem_primesBelow]
            exact ⟨⟨by omega, hp.2.1⟩, (chi5_eq_one_iff p).mp hp.2.2⟩
          · intro p _; rfl
          · intro p _; rfl
          · intro p _; rw [mul_one_div]
        have h2 : (∑ p ∈ Nat.primesBelow (N + 1), (if p = 5 then (1 : ℝ) / 4 else 0)) ≤ 1 / 4 := by
          rw [Finset.sum_ite_eq' (Nat.primesBelow (N + 1)) 5 (fun _ => (1 : ℝ) / 4)]
          split_ifs <;> norm_num
        have h3 := sum_inv_sq_primes_le N
        rw [h1]
        linarith
end FactorialHypergraph
