-- Prove2me | Theorems.hex_1a.hex_26.Thm_SinkhornTropicalCore_fiedler_antisymmetric_cancellation
-- name    : SinkhornTropicalCore.fiedler_antisymmetric_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:09.870034+00:00
-- url     : https://prove2.me/theorems/1a26f02f-92c4-5fac-9f1b-1622ac6e3a9d
-- title:
--   Fiedler antisymmetric cancellation: Theorem 12 (Antisymmetric Fiedler Linear Cancellation & Exact Variance Denominator):
-- statement:
--   Theorem 12 (Antisymmetric Fiedler Linear Cancellation & Exact Variance Denominator):
--       For any antisymmetric vector `v` (`v_n = -v_1`, so `v_1² - v_n² = 0`), the linear
--       `δ`-perturbation term `δ (v_1² - v_n²)` in `vᵀ D_{a(δ)} v` cancels identically,
--       leaving `xᵀ D_{a(δ)} x = (1/n)‖v‖₂² - 4 δ² v_1²` in cleared-denominator form!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.fiedler_antisymmetric_cancellation` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L385-L417

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.fiedler_antisymmetric_cancellation (v1 vn δ normSq n : Int) (hanti : vn = -v1) :
    δ * (v1 * v1 - vn * vn) = 0 ∧
    (normSq + n * δ * (v1 * v1 - vn * vn) - n * (δ * (v1 - vn)) * (δ * (v1 - vn)) =
      normSq - 4 * n * (δ * δ) * (v1 * v1)) := by sorry
