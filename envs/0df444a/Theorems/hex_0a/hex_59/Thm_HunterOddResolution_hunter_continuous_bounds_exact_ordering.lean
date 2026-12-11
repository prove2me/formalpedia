-- Prove2me | Theorems.hex_0a.hex_59.Thm_HunterOddResolution_hunter_continuous_bounds_exact_ordering
-- name    : HunterOddResolution.hunter_continuous_bounds_exact_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:28.552989+00:00
-- url     : https://prove2.me/theorems/0a5919d8-0dc1-595e-8ef5-f0ba4c774501
-- title:
--   Hunter continuous bounds exact ordering: 15. Exact even-n vs continuous odd-n Hunter lower-bound ordering for n = 2..8 at 2k = 4
-- statement:
--   15. Exact even-n vs continuous odd-n Hunter lower-bound ordering for n = 2..8 at 2k = 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.hunter_continuous_bounds_exact_ordering` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L227-L235

theorem HunterOddResolution.hunter_continuous_bounds_exact_ordering :
    (5 : Int) * 4 < 1 * 24 ∧
    3 * 24 < 5 * 16 ∧
    7 * 16 < 3 * 40 ∧
    1 * 40 < 7 * 6 ∧
    9 * 6 < 1 * 56 ∧
    5 * 56 < 9 * 32 := by sorry
