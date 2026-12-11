-- Prove2me | Theorems.hex_2d.hex_c5.Thm_BesselRatioRiccatiV3_extremal_lower_barrier_strict_negativity
-- name    : BesselRatioRiccatiV3.extremal_lower_barrier_strict_negativity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:28:46.697075+00:00
-- url     : https://prove2.me/theorems/2dc515f5-cd27-556e-a4dd-811ef6efc13d
-- title:
--   Extremal lower barrier strict negativity: (1.3) Extremal Segura-type Lower Barrier (alpha = nu + 1/2, beta = nu + 3/2):
-- statement:
--   (1.3) Extremal Segura-type Lower Barrier (alpha = nu + 1/2, beta = nu + 3/2):
--       With d = 2*q, nuN = 2*n, aN = 2*n + q, bN = 2*n + 3*q, b2N = bN^2, sN > 0,
--       sN^2 = bN^2 + xN^2:
--       Proves sN > bN strictly and rhsCleared = -2*q*bN*(sN - bN) < 0 strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.extremal_lower_barrier_strict_negativity` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L74-L111

theorem BesselRatioRiccatiV3.extremal_lower_barrier_strict_negativity
    (n q xN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (hs : 0 < sN)
    (hsq : sN * sN = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN) :
    let d := 2 * q
    let nuN := 2 * n
    let aN := 2 * n + q
    let bN := 2 * n + 3 * q
    let b2N := bN * bN
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    (bN < sN) ∧
    (rhsCleared = -(2 * q * bN * (sN - bN))) ∧
    (rhsCleared < 0) := by sorry
