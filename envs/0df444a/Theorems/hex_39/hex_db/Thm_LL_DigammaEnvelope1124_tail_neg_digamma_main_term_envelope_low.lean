-- Prove2me | Theorems.hex_39.hex_db.Thm_LL_DigammaEnvelope1124_tail_neg_digamma_main_term_envelope_low
-- name    : LL_DigammaEnvelope1124.tail_neg_digamma_main_term_envelope_low
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:25:23.73938+00:00
-- url     : https://prove2.me/theorems/39db764a-ae38-45d9-b8eb-da4037100724
-- title:
--   The digamma main term envelope for $2\le|t|\le3$
-- statement:
--   For every real $t$ with $2\le|t|\le3$, writing $w=5/2+it$, $\big|\log w-\frac1{2w}-\frac1{12w^2}-\big(\frac1{-1/2+it}+\frac1{1/2+it}+\frac1{3/2+it}\big)\big|+\frac2{9375}\le\log|t|+\frac32$, with the principal logarithm.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, page 34, display (4.10), the range 2 to 3.

import Mathlib

open Complex

namespace LL_DigammaEnvelope1124
theorem tail_neg_digamma_main_term_envelope_low (t : ℝ) (h2 : 2 ≤ |t|) (h3 : |t| ≤ 3) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 := by sorry
end LL_DigammaEnvelope1124
