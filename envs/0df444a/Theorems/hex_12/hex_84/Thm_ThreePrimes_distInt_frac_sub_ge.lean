-- Prove2me | Theorems.hex_12.hex_84.Thm_ThreePrimes_distInt_frac_sub_ge
-- name    : ThreePrimes.distInt_frac_sub_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:37.62064+00:00
-- url     : https://prove2.me/theorems/1284b4df-2147-58ac-9937-b58ded8f4d7c
-- title:
--   Farey fractions with denominator ≤ P are 1/P² apart
-- statement:
--   Let $(q, a) \ne (q', a')$ be two reduced fractions with $1 \le q, q' \le P$, $0 \le a < q$, $0 \le a' < q'$. Then $\|a/q - a'/q'\| \ge 1/P^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean#L81-L132

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.distInt_frac_sub_ge {P : ℕ} {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) (hy : y ∈ arcIdx P)
    (hxy : x ≠ y) : 1 / (P : ℝ) ^ 2 ≤ distInt ((x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1) := by sorry
