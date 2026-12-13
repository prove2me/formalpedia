-- Prove2me | solution 1 for ThreePrimes.norm_sum_low_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.596231+00:00
-- url     : https://prove2.me/submissions/9376aa34-ae36-4f04-820f-486d3a58c944

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem vonMangoldt_le_log_of_le' {n N : ℕ} (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg N
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn))

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution (N V : ℕ) (α : ℝ) :
    ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖ ≤ V * Real.log N := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖
      ≤ ∑ n ∈ Ioc 0 N, ‖(low Λ V n : ℂ) * e (n * α)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 N, if n ≤ V then Real.log N else 0 := by
        refine sum_le_sum fun n hn ↦ ?_
        simp only [mem_Ioc] at hn
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, low_apply]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log_of_le' hn.2
        · simp
    _ = ((Ioc 0 N).filter (· ≤ V)).card * Real.log N := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ V * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have : (Ioc 0 N).filter (· ≤ V) ⊆ Ioc 0 V := by
          intro n hn
          simp only [mem_filter, mem_Ioc] at hn ⊢
          omega
        have := card_le_card this
        simp only [Nat.card_Ioc, Nat.sub_zero] at this
        exact_mod_cast this
