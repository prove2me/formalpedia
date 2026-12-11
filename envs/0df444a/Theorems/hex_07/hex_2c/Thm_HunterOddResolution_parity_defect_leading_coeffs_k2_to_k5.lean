-- Prove2me | Theorems.hex_07.hex_2c.Thm_HunterOddResolution_parity_defect_leading_coeffs_k2_to_k5
-- name    : HunterOddResolution.parity_defect_leading_coeffs_k2_to_k5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:10.682693+00:00
-- url     : https://prove2.me/theorems/072c5652-623e-5912-bd0b-d0c69693ca26
-- title:
--   Parity defect leading coeffs k2 to k5: 12. Exact O(n^{-3}) parity-defect leading rational numerators for k = 2, 3, 4, 5:
-- statement:
--   12. Exact O(n^{-3}) parity-defect leading rational numerators for k = 2, 3, 4, 5:
--       (20/9)*k*(k-1) = 40/9, 40/3, 80/3, 400/9.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.parity_defect_leading_coeffs_k2_to_k5` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L196-L203

theorem HunterOddResolution.parity_defect_leading_coeffs_k2_to_k5 :
    20 * 2 * 1 = 40 ∧
    20 * 3 * 2 = 3 * 40 ∧
    20 * 4 * 3 = 3 * 80 ∧
    20 * 5 * 4 = 400 := by sorry
