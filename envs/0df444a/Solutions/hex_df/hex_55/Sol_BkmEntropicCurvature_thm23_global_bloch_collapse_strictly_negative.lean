-- Prove2me | solution 1 for BkmEntropicCurvature.thm23_global_bloch_collapse_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:22:51.313601+00:00
-- url     : https://prove2.me/submissions/a4884650-61ef-409e-a472-f87bf3af986e

theorem solution (g eta r s ar : Int)
    (hg : g > 0) (heta : eta > 0) (har : ar > r) (hs : s < 0) :
    2 * eta * g * (ar - r) * s < 0 := by
  have h1 : 2 * eta * g > 0 := Int.mul_pos (by omega) hg
  have h2 : ar - r > 0 := by omega
  have h3 : 2 * eta * g * (ar - r) > 0 := Int.mul_pos h1 h2
  have hns : -s > 0 := by omega
  have hp : 2 * eta * g * (ar - r) * (-s) > 0 := Int.mul_pos h3 hns
  have heq : 2 * eta * g * (ar - r) * (-s) = -(2 * eta * g * (ar - r) * s) := by grind
  omega
