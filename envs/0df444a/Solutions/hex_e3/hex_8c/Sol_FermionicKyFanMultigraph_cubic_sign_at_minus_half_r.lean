-- Prove2me | solution 1 for FermionicKyFanMultigraph.cubic_sign_at_minus_half_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:41:05.595751+00:00
-- url     : https://prove2.me/submissions/1dd52a65-5ff4-44f9-930c-16351af9f972

import Mathlib.Tactic

theorem solution (r a : Int) (hr : 2 ≤ r) (ha : 1 ≤ a) :
    0 < 5 * a * r * r - 2 * a * r + a - 4 * r * r + 4 * r := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr), mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hr)) (sub_nonneg.2 hr)]
