-- Prove2me | solution 1 for FactorialHypergraph.rootCount_mul_hFactor_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:38:34.495682+00:00
-- url     : https://prove2.me/submissions/4e54ef64-87f0-4c51-a084-664599cdf74e

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_c4.hex_8b.Thm_FactorialHypergraph_rootCount_five
import Theorems.hex_b1.hex_62.Thm_FactorialHypergraph_rootCount_five_pow
import Theorems.hex_12.hex_6a.Thm_FactorialHypergraph_rootCount_prime_pow_le_two
import Theorems.hex_a7.hex_44.Thm_FactorialHypergraph_rootCount_prime_pow_eq_zero
import Theorems.hex_2e.hex_05.Thm_FactorialHypergraph_rootCount_eq_factorization_prod
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} (hm : m ≠ 0) :
    (rootCount m : ℝ) * hFactor m ≤ gMaj m := by
  classical
  have hR : (rootCount m : ℝ)
      = ∏ p ∈ m.primeFactors, (rootCount (p ^ m.factorization p) : ℝ) := by
    rw [rootCount_eq_factorization_prod hm, Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hH : hFactor m
      = ∏ p ∈ m.primeFactors, (if p % 5 = 1 ∨ p % 5 = 4 then (1 - 2 / (p : ℝ))⁻¹ else 1) := by
    rw [hFactor, Finset.prod_filter]
  rw [hR, hH, ← Finset.prod_mul_distrib, gMaj]
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : (0 : ℝ) ≤ (if p % 5 = 1 ∨ p % 5 = 4 then (1 - 2 / (p : ℝ))⁻¹ else 1) := by
      split_ifs with h1
      · have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hpp ((chi5_eq_one_iff p).mpr h1)
        have h11' : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
        have hd : 2 / (p : ℝ) ≤ 2 / 11 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h11'
        have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
        exact le_of_lt (inv_pos.mpr hpos)
      · norm_num
    exact mul_nonneg (by positivity) this
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hm (Nat.dvd_of_mem_primeFactors hp)
    by_cases h1 : p % 5 = 1 ∨ p % 5 = 4
    · have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hpp ((chi5_eq_one_iff p).mpr h1)
      have h11' : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hfac : (1 - 2 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 2) := by
        rw [show (1 : ℝ) - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) by field_simp]
        rw [inv_div]
      have hRle : (rootCount (p ^ m.factorization p) : ℝ) ≤ 2 := by
        exact_mod_cast rootCount_prime_pow_le_two hpp hk
      have hpos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 2) := by positivity
      simp only [gLoc, if_pos h1, hfac]
      calc (rootCount (p ^ m.factorization p) : ℝ) * ((p : ℝ) / ((p : ℝ) - 2))
          ≤ 2 * ((p : ℝ) / ((p : ℝ) - 2)) := by
            exact mul_le_mul_of_nonneg_right hRle (le_of_lt hpos)
        _ = 2 * (p : ℝ) / ((p : ℝ) - 2) := by ring
    · simp only [gLoc, if_neg h1, mul_one]
      by_cases h5 : p = 5
      · subst h5
        rw [if_pos rfl]
        rcases Nat.lt_or_ge (m.factorization 5) 2 with hlt | hge
        · have : m.factorization 5 = 1 := by omega
          rw [this]
          simp [rootCount_five]
        · rw [rootCount_five_pow hge]
          norm_num
      · rw [if_neg h5]
        have hchi : chi5 p ≠ 1 := by
          simp only [ne_eq, chi5_eq_one_iff]
          exact h1
        rw [rootCount_prime_pow_eq_zero hpp h5 hchi hk]
        norm_num
end FactorialHypergraph
