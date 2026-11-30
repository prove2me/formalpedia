-- Prove2me | solution 1 for LL_Decomp1555b.ramare_mu_phi
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T18:57:14.771129+00:00
-- url     : https://prove2.me/submissions/4118b802-3fd7-4545-8836-6b2540d14700

import Mathlib
import Definitions.hex_c2.hex_47.Def_LL_Decomp1555b_muPhi
import Theorems.hex_d6.hex_98.Thm_TaoFivePrimes_ramare_squarefree_totient_sum_le_small
import Theorems.hex_01.hex_73.Thm_TaoFivePrimes_ramare_squarefree_totient_sum_le_large

open Real Finset LL_Decomp1555b
open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

theorem solution {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, muPhi n ≤ log N + 1.4709 := by
  have hsum :
      (∑ n ∈ Icc 1 N, muPhi n) =
        ∑ n ∈ Icc 1 N, if Squarefree n then (1 : ℝ) / Nat.totient n else 0 := by
    refine Finset.sum_congr rfl ?_
    intro n _
    unfold LL_Decomp1555b.muPhi
    by_cases hsq : Squarefree n
    · rw [if_pos hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
      have hsq1 : ((((-1 : ℤ) ^ ArithmeticFunction.cardFactors n : ℤ) : ℝ) ^ 2) = 1 := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hsq1]
    · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  rw [hsum]
  by_cases hle : N ≤ 142300
  · exact TaoFivePrimes.ramare_squarefree_totient_sum_le_small N hN hle
  · have hbig := TaoFivePrimes.ramare_squarefree_totient_sum_le_large N (by omega)
    linarith
