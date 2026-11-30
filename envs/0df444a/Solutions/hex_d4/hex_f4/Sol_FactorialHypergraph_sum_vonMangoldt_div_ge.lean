-- Prove2me | solution 1 for FactorialHypergraph.sum_vonMangoldt_div_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:31.193437+00:00
-- url     : https://prove2.me/submissions/1d4a50df-9804-4176-90d2-24d56accd9b2

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_66.hex_fe.Thm_FactorialHypergraph_sum_log_ge
import Theorems.hex_13.hex_81.Thm_FactorialHypergraph_sum_log_eq_sum_vonMangoldt_mul_floor


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hupper : ∑ n ∈ Finset.Icc 1 N, Real.log n
      ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n := by
    rw [sum_log_eq_sum_vonMangoldt_mul_floor N, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ hd0]
      exact_mod_cast Nat.div_mul_le_self N d
    calc ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)
        ≤ ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hfloor hΛ
      _ = (N : ℝ) * (ArithmeticFunction.vonMangoldt d / d) := by ring
  have hlow := sum_log_ge N
  have key : (N : ℝ) * (Real.log N - 1)
      ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n := by
    nlinarith
  exact le_of_mul_le_mul_left key hN0
end FactorialHypergraph
