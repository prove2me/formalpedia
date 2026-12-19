-- Prove2me | solution 1 for CVQKD.Gaussian.betaIntegral_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:01.903715+00:00
-- url     : https://prove2.me/submissions/8cc67e61-1f67-4fda-af80-61c4bbc36450

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Theorems.hex_57.hex_1d.Thm_CVQKD_Gaussian_betaIntegral_eq_inv

noncomputable section

section
open MeasureTheory Set Polynomial
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem coefficient_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    0 < ((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) := by
  apply mul_pos
  · exact_mod_cast (show 0 < n + j - 3 by omega)
  · exact_mod_cast Nat.choose_pos (show j ≤ n + j - 4 by omega)
end CVQKD.Gaussian
end

open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : 0 < betaIntegral n j := by
  rw [betaIntegral_eq_inv hn j]
  exact inv_pos.mpr (coefficient_pos hn j)
