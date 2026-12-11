-- Prove2me | Theorems.hex_25.hex_00.Thm_BarnardSteinerbergerSharp_regime_II_boundary_lt_parabola
-- name    : BarnardSteinerbergerSharp.regime_II_boundary_lt_parabola
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:46:56.594264+00:00
-- url     : https://prove2.me/theorems/25005fa0-0d36-5d0f-bb33-9e8bbfc1cca8
-- title:
--   Regime II boundary lt parabola
-- statement:
--   Exact comparison with Regime II boundary a = 1/2: J(f_{1/2}) = (pi+4)/(2*sqrt(2)*pi) < 0.8038 < C3* Cleared: (pi + 4)^2 < 8 * pi^2 * (8038/10000)^2 for pi in (3.14159, 3.14160)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.regime_II_boundary_lt_parabola` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L497-L499

theorem BarnardSteinerbergerSharp.regime_II_boundary_lt_parabola :
    (314160 + 400000 : Int) * (314160 + 400000) * 10000 * 10000 <
      8 * 314159 * 314159 * 8038 * 8038 := by sorry
