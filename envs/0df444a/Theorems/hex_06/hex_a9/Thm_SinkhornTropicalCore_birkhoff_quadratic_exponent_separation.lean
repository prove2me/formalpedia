-- Prove2me | Theorems.hex_06.hex_a9.Thm_SinkhornTropicalCore_birkhoff_quadratic_exponent_separation
-- name    : SinkhornTropicalCore.birkhoff_quadratic_exponent_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:57.68927+00:00
-- url     : https://prove2.me/theorems/06a9ebfb-0f19-5472-b4ef-a29ff82222da
-- title:
--   Birkhoff quadratic exponent separation: Theorem 10 (Exponential-in-n² Birkhoff-vs-True Exponent Separation):
-- statement:
--   Theorem 10 (Exponential-in-n² Birkhoff-vs-True Exponent Separation):
--       On 1D quadratic transport `C(i, j) = (i - j)²` on `{0, …, n - 1}`, the Birkhoff
--       exponent is `(n - 1)²` while the true Karp-Arrhenius exponent is `1`, leaving an
--       exact excess `(n - 1)² - 1 = n (n - 2)` strictly positive for every `n ≥ 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.birkhoff_quadratic_exponent_separation` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L352-L367

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.birkhoff_quadratic_exponent_separation (n : Int) (hn : 3 ≤ n) :
    (n - 1) * (n - 1) - 1 = n * (n - 2) ∧ 3 ≤ (n - 1) * (n - 1) - 1 := by sorry
