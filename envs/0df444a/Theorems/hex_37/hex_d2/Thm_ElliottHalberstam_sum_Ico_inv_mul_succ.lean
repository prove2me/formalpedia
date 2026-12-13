-- Prove2me | Theorems.hex_37.hex_d2.Thm_ElliottHalberstam_sum_Ico_inv_mul_succ
-- name    : ElliottHalberstam.sum_Ico_inv_mul_succ
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:53:06.74503+00:00
-- url     : https://prove2.me/theorems/37d2ec47-1be6-5ac8-ae1a-729fbcc8da7d
-- title:
--   A telescoping sum of 1/(d(d+1))
-- statement:
--   For natural numbers $1 \le Q_1 \le R$,
--   $$\sum_{Q_1 \le d < R} \frac{1}{d(d+1)} = \frac{1}{Q_1} - \frac{1}{R}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L222-L232

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_Ico_inv_mul_succ {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {R : ℕ} (hR : Q₁ ≤ R) :
    ∑ d ∈ Ico Q₁ R, (1 : ℝ) / ((d : ℝ) * (d + 1)) = 1 / Q₁ - 1 / R := by sorry
