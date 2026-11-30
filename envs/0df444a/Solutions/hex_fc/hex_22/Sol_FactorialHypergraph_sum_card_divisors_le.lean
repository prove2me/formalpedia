-- Prove2me | solution 1 for FactorialHypergraph.sum_card_divisors_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:11:32.174888+00:00
-- url     : https://prove2.me/submissions/6cda4427-09b8-411f-8d3f-66900cb72de5

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_ab.hex_06.Thm_FactorialHypergraph_sum_Icc_divisors_swap
import Theorems.hex_51.hex_1b.Thm_FactorialHypergraph_sum_inv_le_one_add_log


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) ≤ (M : ℝ) * (1 + Real.log M) := by
  classical
  have hswap := sum_Icc_divisors_swap M (fun _ _ => (1 : ℝ))
  have hL : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, (1 : ℝ)
      = ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR : ∑ d ∈ Finset.Icc 1 M, ∑ _m ∈ Finset.Icc 1 (M / d), (1 : ℝ)
      = ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    simp
  rw [hL, hR] at hswap
  rw [hswap]
  calc ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (d : ℝ)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        simp only [Finset.mem_Icc] at hd
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
        rw [mul_one_div, le_div_iff₀ hd0]
        exact_mod_cast Nat.div_mul_le_self M d
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log M) (by positivity)
end FactorialHypergraph
