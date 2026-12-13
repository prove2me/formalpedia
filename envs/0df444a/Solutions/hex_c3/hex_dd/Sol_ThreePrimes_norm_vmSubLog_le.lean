-- Prove2me | solution 1 for ThreePrimes.norm_vmSubLog_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:19.52726+00:00
-- url     : https://prove2.me/submissions/18ff755d-1cd1-41c0-91b0-56401c7a81fc

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmSubLog k n‖ ≤ (1 + Real.log n) ^ (k + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have hΛ : ‖(Λ n : ℂ) - 1‖ ≤ 1 + Real.log n := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_one, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  rw [vmSubLog, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    pow_succ']
  exact mul_le_mul hΛ (pow_le_pow_left₀ hlog (by linarith) k) (by positivity) (by linarith)
