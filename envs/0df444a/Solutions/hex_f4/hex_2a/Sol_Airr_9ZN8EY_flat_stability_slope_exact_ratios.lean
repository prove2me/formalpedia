-- Prove2me | solution 1 for Airr_9ZN8EY.flat_stability_slope_exact_ratios
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:37:34.556312+00:00
-- url     : https://prove2.me/submissions/ee5f0699-6d9d-4972-b98f-c937a95291a8

theorem solution :
    -- Exact flat-background stability linear slope B = k_pl * N_p * L * (L - 1):
    -- Z4 raw: 1 * 6 * 4 * 3 = 72
    -- D4 raw: 1 * 8 * 3 * 2 = 48  (ratio 72/48 = 3/2)
    -- D4 continuum (k_pl = 1/2): 4 * 3 * 2 = 24  (ratio 72/24 = 3)
    -- Exact Zeeman degree k_pl * N_p * (L - 1):
    -- Z4 raw: 6 * 3 = 18; D4 raw: 8 * 2 = 16 (< 18); D4 cont: 4 * 2 = 8 (< 18)
    (6 * 4 * 3 = 72) ∧ (8 * 3 * 2 = 48) ∧ (4 * 3 * 2 = 24) ∧
    (48 * 3 = 72 * 2) ∧ (24 * 3 = 72) ∧ (8 * 2 < 6 * 3) ∧ (4 * 2 < 6 * 3) := by
  decide
