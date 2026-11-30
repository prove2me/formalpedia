-- Prove2me | solution 1 for FactorialHypergraph.sum_gMaj_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:03:06.986134+00:00
-- url     : https://prove2.me/submissions/58594260-dc6d-49df-9873-fc578132a856

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_23.hex_98.Thm_FactorialHypergraph_sum_Icc_le_prod_primesBelow
import Theorems.hex_36.hex_61.Thm_FactorialHypergraph_local_sum_gMaj_le
import Theorems.hex_e2.hex_0b.Thm_FactorialHypergraph_sum_gLoc_div_le
import Theorems.hex_3f.hex_72.Thm_FactorialHypergraph_gLoc_nonneg
import Theorems.hex_d6.hex_82.Thm_FactorialHypergraph_gMaj_mul_of_coprime
import Theorems.hex_ea.hex_d0.Thm_FactorialHypergraph_gMaj_nonneg
import Theorems.hex_89.hex_dc.Thm_FactorialHypergraph_gMaj_one
import Theorems.hex_a0.hex_7a.Thm_FactorialHypergraph_sum_inv_primes_chi5


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, gMaj m / (m : ℝ) ≤ C * (1 + Real.log N) := by
  obtain ⟨C, hC0, hCN⟩ := sum_inv_primes_chi5
  refine ⟨max (Real.exp (2 * C + 10)) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro N hN
  set K := max (Real.exp (2 * C + 10)) 1 with hK
  have hK1 : (1 : ℝ) ≤ K := le_max_right _ _
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.lt_or_ge N 3 with hsmall | hbig
  · interval_cases N
    · simp [gMaj_one]
      linarith
    · rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      have h2 : gMaj 2 = 0 := by
        rw [gMaj, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
        norm_num [gLoc]
      rw [h2, gMaj_one]
      norm_num
      have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
  · have hf0 : ∀ n : ℕ, 0 ≤ gMaj n / (n : ℝ) :=
      fun n => div_nonneg (gMaj_nonneg n) (by positivity)
    have hf1 : gMaj 1 / ((1 : ℕ) : ℝ) = 1 := by simp [gMaj_one]
    have hmul : ∀ x y : ℕ, Nat.Coprime x y →
        gMaj (x * y) / ((x * y : ℕ) : ℝ) = (gMaj x / (x : ℝ)) * (gMaj y / (y : ℝ)) := by
      intro x y hxy
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · have : y = 1 := by simpa [Nat.Coprime] using hxy
        subst this; simp
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · have : x = 1 := by simpa [Nat.Coprime] using hxy
        subst this; simp
      rw [gMaj_mul_of_coprime hx.ne' hy.ne' hxy]
      push_cast
      field_simp
    have hE : N < 2 ^ (N + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    have stepA := sum_Icc_le_prod_primesBelow (fun m => gMaj m / (m : ℝ)) hf0 hf1 hmul N N hE
    have stepB : ∏ p ∈ Nat.primesBelow (N + 1),
          ∑ e ∈ Finset.range (N + 1), gMaj (p ^ e) / ((p ^ e : ℕ) : ℝ)
        ≤ ∏ p ∈ Nat.primesBelow (N + 1), (1 + gLoc p / ((p : ℝ) - 1)) := by
      refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun e _ => hf0 _)) ?_
      intro p hp
      have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hloc := local_sum_gMaj_le hpp N
      push_cast at hloc ⊢
      exact hloc
    have stepC : ∏ p ∈ Nat.primesBelow (N + 1), (1 + gLoc p / ((p : ℝ) - 1))
        ≤ Real.exp (∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod ?_ ?_
      · intro p hp
        have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have : 0 ≤ gLoc p / ((p : ℝ) - 1) := div_nonneg (gLoc_nonneg hpp) (by linarith)
        linarith
      · intro p _
        rw [add_comm]
        exact Real.add_one_le_exp _
    have stepD := sum_gLoc_div_le N
    have hCNN := hCN N hbig
    have hS : (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        ≤ Real.log (Real.log N) / 2 + C := by
      have := (abs_le.mp hCNN).2
      linarith
    have hfinal : Real.exp (∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1))
        ≤ Real.exp (2 * C + 10) * Real.log N := by
      have hle : (∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1))
          ≤ Real.log (Real.log N) + (2 * C + 10) := by linarith
      calc Real.exp (∑ p ∈ Nat.primesBelow (N + 1), gLoc p / ((p : ℝ) - 1))
          ≤ Real.exp (Real.log (Real.log N) + (2 * C + 10)) := Real.exp_le_exp.mpr hle
        _ = Real.log N * Real.exp (2 * C + 10) := by
            rw [Real.exp_add, Real.exp_log]
            have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbig
            have := Real.log_lt_log (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) < (N : ℝ))
            simpa using this
        _ = Real.exp (2 * C + 10) * Real.log N := by ring
    have hKge : Real.exp (2 * C + 10) ≤ K := le_max_left _ _
    calc ∑ m ∈ Finset.Icc 1 N, gMaj m / (m : ℝ) ≤ _ := stepA
      _ ≤ _ := stepB
      _ ≤ _ := stepC
      _ ≤ Real.exp (2 * C + 10) * Real.log N := hfinal
      _ ≤ K * (1 + Real.log N) := by nlinarith
end FactorialHypergraph
