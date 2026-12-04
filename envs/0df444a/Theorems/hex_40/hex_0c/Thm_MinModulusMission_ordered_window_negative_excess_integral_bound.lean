-- Prove2me | Theorems.hex_40.hex_0c.Thm_MinModulusMission_ordered_window_negative_excess_integral_bound
-- name    : MinModulusMission.ordered_window_negative_excess_integral_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T17:35:43.324256+00:00
-- url     : https://prove2.me/theorems/400c1f74-c044-4daf-b204-c4b102c1b162
-- title:
--   The negative-excess integral in the ordered-window certificate
-- statement:
--   For every positive integer $a$, the following bound holds:
--
--   $$4(a+1)\int_0^{1/2}\int_{u^2/2}^{1/2}(1-4z^2)^a\,dz\,du\;\ge\;\frac{397}{384}.$$
--
--   The left side is the normalized ordered-window event probability for a set pair with $a$ positive coordinates and $a+1$ negative coordinates. This is the excess-minus-one analytic case of the certificate for the crossing set-pair inequality (Lemma B) in the min-modulus mission. The bound is uniform in $a$ and eliminates the special-function numerical estimates previously used for this case. Its interpretation as an event probability is separate from this integral inequality.
-- source:
--   Negative-excess exact formula for Lemma B (unpublished notes on escaping paths). New elementary proof, 2026-10-15.

import Mathlib

theorem MinModulusMission.ordered_window_negative_excess_integral_bound (a : ℕ) (ha : 1 ≤ a) :
    (397 / 384 : ℝ) ≤ 4 * ((a : ℝ) + 1) *
      ∫ u in (0 : ℝ)..(1 / 2), ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by sorry
