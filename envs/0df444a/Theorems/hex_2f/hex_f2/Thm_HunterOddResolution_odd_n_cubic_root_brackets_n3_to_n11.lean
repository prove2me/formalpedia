-- Prove2me | Theorems.hex_2f.hex_f2.Thm_HunterOddResolution_odd_n_cubic_root_brackets_n3_to_n11
-- name    : HunterOddResolution.odd_n_cubic_root_brackets_n3_to_n11
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:16.732212+00:00
-- url     : https://prove2.me/theorems/2ff21be2-924e-51db-941f-ba93a5843380
-- title:
--   Odd n cubic root brackets n3 to n11: 13. Exact universal cubic root certificates for odd n = 3, 5, 7, 9, 11 at 2k = 4
-- statement:
--   13. Exact universal cubic root certificates for odd n = 3, 5, 7, 9, 11 at 2k = 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.odd_n_cubic_root_brackets_n3_to_n11` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L205-L214

theorem HunterOddResolution.odd_n_cubic_root_brackets_n3_to_n11 :
    let P (r p q : Int) : Int :=
      r * (r + 1) * p^3 + 3 * (r + 1) * p^2 * q + 6 * r * p * q^2 - 6 * q^3
    P 1 58740 100000 < 0 ∧ P 1 58741 100000 > 0 ∧
    P 2 37113 100000 < 0 ∧ P 2 37114 100000 > 0 ∧
    P 3 27106 100000 < 0 ∧ P 3 27107 100000 > 0 ∧
    P 4 21342 100000 < 0 ∧ P 4 21343 100000 > 0 ∧
    P 5 17597 100000 < 0 ∧ P 5 17598 100000 > 0 := by sorry
