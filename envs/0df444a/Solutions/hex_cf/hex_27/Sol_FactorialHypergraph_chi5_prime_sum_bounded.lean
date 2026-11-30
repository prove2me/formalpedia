-- Prove2me | solution 1 for FactorialHypergraph.chi5_prime_sum_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:31:34.098185+00:00
-- url     : https://prove2.me/submissions/e493ebb1-931b-4a70-9778-38155454b3eb

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_d7.hex_57.Thm_FactorialHypergraph_sum_vonMangoldt_nonprime_le
import Theorems.hex_e4.hex_11.Thm_FactorialHypergraph_filter_prime_Icc_eq
import Theorems.hex_3c.hex_3b.Thm_FactorialHypergraph_abs_chi5_le_one
import Theorems.hex_f0.hex_c5.Thm_FactorialHypergraph_chi5_vonMangoldt_sum_bounded
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |∑ p ∈ primesLE N, chi5 p * Real.log p / p| ≤ C := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := chi5_vonMangoldt_sum_bounded
  obtain ⟨C₃, hC₃0, hC₃⟩ := sum_vonMangoldt_nonprime_le
  refine ⟨C₁ + C₃, by linarith, fun N => ?_⟩
  set A := ∑ p ∈ primesLE N, chi5 p * Real.log p / p with hA
  set B := ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
      chi5 n * ArithmeticFunction.vonMangoldt n / n with hB
  have hsplit : ∑ n ∈ Finset.Icc 1 N, chi5 n * ArithmeticFunction.vonMangoldt n / n = A + B := by
    rw [hA, hB, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => Nat.Prime n)]
    congr 1
    rw [filter_prime_Icc_eq N]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
  have htail : |B| ≤ C₃ := by
    rw [hB]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun n _ => ?_)) (hC₃ N)
    have hnn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n / n :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
    calc |chi5 n * ArithmeticFunction.vonMangoldt n / n|
        = |chi5 n| * (ArithmeticFunction.vonMangoldt n / n) := by
          rw [mul_div_assoc, abs_mul, abs_of_nonneg hnn]
      _ ≤ 1 * (ArithmeticFunction.vonMangoldt n / n) :=
          mul_le_mul_of_nonneg_right (abs_chi5_le_one n) hnn
      _ = ArithmeticFunction.vonMangoldt n / n := one_mul _
  have h1 := hC₁ N
  rw [hsplit] at h1
  have hAeq : A = (A + B) - B := by ring
  have hb : |(A + B) - B| ≤ |A + B| + |B| := abs_sub (A + B) B
  rw [hAeq]
  linarith
end FactorialHypergraph
