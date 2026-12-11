-- Prove2me | Theorems.hex_18.hex_78.Thm_HunterOddResolution_weight_gap_nonneg
-- name    : HunterOddResolution.weight_gap_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:10.416858+00:00
-- url     : https://prove2.me/theorems/18787333-aa7e-58ad-b9b0-4e16174f4784
-- title:
--   Weight gap nonneg: 2. Exact degree-4 weight dominance n/(n+1) >= 1/2 for all n >= 1 (cleared: n + 1 <= 2*n)
-- statement:
--   2. Exact degree-4 weight dominance n/(n+1) >= 1/2 for all n >= 1 (cleared: n + 1 <= 2*n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.weight_gap_nonneg` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L23-L26

theorem HunterOddResolution.weight_gap_nonneg (n : Nat) (hn : 1 ≤ n) : n + 1 ≤ 2 * n := by sorry
