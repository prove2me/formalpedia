-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:03:29.274563+00:00
-- url     : https://prove2.me/submissions/30242718-ded7-4b94-a44a-1109f58f2a00

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
import Theorems.hex_5d.hex_ec.Thm_FactorialHypergraph_sieveProduct_eq_chi
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one
import Theorems.hex_a0.hex_7a.Thm_FactorialHypergraph_sum_inv_primes_chi5


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 16 ≤ z → sieveProduct 1 z ≤ C / Real.log z := by
  obtain ⟨C, hC0, hCN⟩ := sum_inv_primes_chi5
  refine ⟨2 * Real.exp (2 * C), by positivity, ?_⟩
  intro z hz
  set W := ⌊z⌋₊ with hW
  have hz0 : (0 : ℝ) < z := by linarith
  have hW16 : 16 ≤ W := Nat.le_floor (by exact_mod_cast hz)
  have hW3 : 3 ≤ W := by omega
  -- the sieve product is at most `exp (-2 ∑ 1/ℓ)`
  have hbound : sieveProduct 1 z
      ≤ Real.exp (-(2 * ∑ p ∈ Finset.Icc 1 W with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)) := by
    rw [sieveProduct_eq_chi]
    have hsubset : ((sievePrimes 1 z).filter (fun ℓ => ℓ % 5 = 1 ∨ ℓ % 5 = 4))
        = (Finset.Icc 1 W).filter (fun p => Nat.Prime p ∧ chi5 p = 1) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_sievePrimes]
      constructor
      · rintro ⟨⟨hle, hp, -⟩, hchi⟩
        exact ⟨⟨hp.one_lt.le, hle⟩, hp, (chi5_eq_one_iff ℓ).mpr hchi⟩
      · rintro ⟨⟨-, hle⟩, hp, hchi⟩
        have hchi' := (chi5_eq_one_iff ℓ).mp hchi
        refine ⟨⟨hle, hp, ?_⟩, hchi'⟩
        intro hdvd
        have h11 : (11 : ℕ) ≤ ℓ := eleven_le_of_chi5_eq_one hp hchi
        have hle10 : ℓ ≤ 10 := Nat.le_of_dvd (by norm_num) (by simpa using hdvd)
        omega
    rw [hsubset]
    have hstep : ∏ p ∈ Finset.Icc 1 W with (Nat.Prime p ∧ chi5 p = 1), (1 - 2 / (p : ℝ))
        ≤ ∏ p ∈ Finset.Icc 1 W with (Nat.Prime p ∧ chi5 p = 1),
            Real.exp (-(2 * ((1 : ℝ) / p))) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hp.2.1 hp.2.2
        have h11' : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
        have : (2 : ℝ) / (p : ℝ) ≤ 2 / 11 := by gcongr
        linarith
      · intro p _
        have hle := Real.add_one_le_exp (-(2 * ((1 : ℝ) / p)))
        have heq : -(2 * ((1 : ℝ) / p)) + 1 = 1 - 2 / (p : ℝ) := by ring
        rw [heq] at hle
        exact hle
    refine le_trans hstep (le_of_eq ?_)
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  -- the Mertens lower bound
  have hCW := hCN W hW3
  have hlow : Real.log (Real.log W) / 2 - C
      ≤ ∑ p ∈ Finset.Icc 1 W with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p := by
    have := (abs_le.mp hCW).1
    linarith
  have hWz : (Real.log z) / 2 ≤ Real.log W := by
    have hfl : (z : ℝ) - 1 ≤ (W : ℝ) := by
      have := Nat.sub_one_lt_floor z
      linarith
    have hWpos : (0 : ℝ) < (W : ℝ) := by
      have : (16 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW16
      linarith
    have hhalf : z / 2 ≤ (W : ℝ) := by linarith
    have h1 : Real.log (z / 2) ≤ Real.log W := Real.log_le_log (by linarith) hhalf
    have h2 : Real.log (z / 2) = Real.log z - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have h3 : Real.log 2 ≤ Real.log z / 2 := by
      have hlz : Real.log 16 ≤ Real.log z := Real.log_le_log (by norm_num) hz
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [h16] at hlz
      have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    linarith
  have hlogz : (0 : ℝ) < Real.log z := by
    have : Real.log 16 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    have : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    linarith
  have hlogW : (0 : ℝ) < Real.log W := by linarith
  -- combine
  calc sieveProduct 1 z
      ≤ Real.exp (-(2 * ∑ p ∈ Finset.Icc 1 W with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)) :=
        hbound
    _ ≤ Real.exp (-(2 * (Real.log (Real.log W) / 2 - C))) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = Real.exp (2 * C) / Real.log W := by
        rw [show -(2 * (Real.log (Real.log W) / 2 - C)) = 2 * C + (-Real.log (Real.log W)) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hlogW]
        rw [div_eq_mul_inv]
    _ ≤ Real.exp (2 * C) / (Real.log z / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hWz
    _ = 2 * Real.exp (2 * C) / Real.log z := by
        rw [div_div_eq_mul_div]; ring
end FactorialHypergraph
