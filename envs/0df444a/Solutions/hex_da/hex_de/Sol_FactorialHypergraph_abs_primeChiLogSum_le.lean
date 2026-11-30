-- Prove2me | solution 1 for FactorialHypergraph.abs_primeChiLogSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:32:27.819248+00:00
-- url     : https://prove2.me/submissions/8bdd4e31-3a54-4dcf-9c44-43919decc5a6

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_f6.hex_bc.Thm_FactorialHypergraph_sum_sdiff_vonMangoldt_div_le
import Theorems.hex_25.hex_d4.Thm_FactorialHypergraph_chi5_vonMangoldt_sum_split
import Theorems.hex_0f.hex_5f.Thm_FactorialHypergraph_abs_U_le
import Theorems.hex_3c.hex_3b.Thm_FactorialHypergraph_abs_chi5_le_one
import Theorems.hex_6d.hex_63.Thm_FactorialHypergraph_sum_log_div_mul_pred_bounded


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |primeChiLogSum N| ≤ C := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_log_div_mul_pred_bounded
  refine ⟨12 * (2 + 2 * (Real.log 4 + 4)) + C₂, by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith, ?_⟩
  intro N
  have hsplit := chi5_vonMangoldt_sum_split N
  have hU := abs_U_le N
  have htail : |∑ n ∈ (Finset.Icc 1 N) \ primesLE N, chi5 n * vonMangoldt n / n| ≤ C₂ := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hb : ∀ n ∈ (Finset.Icc 1 N) \ primesLE N,
        |chi5 n * vonMangoldt n / n| ≤ vonMangoldt n / n := by
      intro n _
      have h0 : (0 : ℝ) ≤ vonMangoldt n / n := by
        have := vonMangoldt_nonneg (n := n)
        positivity
      have hrw : |chi5 n * vonMangoldt n / n| = |chi5 n| * (vonMangoldt n / n) := by
        rw [show chi5 n * vonMangoldt n / n = chi5 n * (vonMangoldt n / n) by ring, abs_mul,
          abs_of_nonneg h0]
      rw [hrw]
      nlinarith [abs_chi5_le_one n, abs_nonneg (chi5 n)]
    exact le_trans (Finset.sum_le_sum hb) (le_trans (sum_sdiff_vonMangoldt_div_le N) (hC₂ N))
  have : primeChiLogSum N
      = U N - ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, chi5 n * vonMangoldt n / n := by
    rw [hsplit]; ring
  rw [this]
  exact le_trans (abs_sub _ _) (add_le_add hU htail)
end FactorialHypergraph
