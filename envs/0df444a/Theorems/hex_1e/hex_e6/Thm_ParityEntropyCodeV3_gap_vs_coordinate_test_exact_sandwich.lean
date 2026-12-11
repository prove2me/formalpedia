-- Prove2me | Theorems.hex_1e.hex_e6.Thm_ParityEntropyCodeV3_gap_vs_coordinate_test_exact_sandwich
-- name    : ParityEntropyCodeV3.gap_vs_coordinate_test_exact_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:04.5021+00:00
-- url     : https://prove2.me/theorems/1ee66c57-940f-5606-959e-47fae076965d
-- title:
--   Gap vs coordinate test exact sandwich: (1.7) Unconditional exact sharp two-sided sandwich between gap_rho(t) and single-coordinate test bound:
-- statement:
--   (1.7) Unconditional exact sharp two-sided sandwich between gap_rho(t) and single-coordinate test bound:
--       For ANY n >= 2 (R >= 2m > 0) and 0 < |p| < q (0 < t^2 < 1), let
--         L = (1 - m/R) * m * (1 - t^2),  U = m * (1 - t^2),  Delta = R^2 - 4(1 - t^2)m(R - m).
--       Since 0 < L < U <= R/2, the real lower root gap_rho(t) = (R - sqrt(Delta))/2 satisfies
--         L < gap_rho(t) < U  iff  (R - 2*U)^2 < Delta < (R - 2*L)^2.
--       Clearing positive denominators (R^2 * q^4), this theorem proves UNCONDITIONALLY over all Int
--       (without assuming gap_rho(t) is rational!):
--         (i)   0 < R*q^2 - 2*m*(q^2 - p^2)  [i.e. R - 2*U > 0];
--         (ii)  0 < R^2*q^2 - 2*m*(R - m)*(q^2 - p^2)  [i.e. R - 2*L > 0];
--         (iii) (R*q^2 - 2*m*(q^2 - p^2))^2 < q^2*(R^2*q^2 - 4*m*(R - m)*(q^2 - p^2))  [(R - 2*U)^2 < Delta];
--         (iv)  R^2*q^2*(R^2*q^2 - 4*m*(R - m)*(q^2 - p^2)) < (R^2*q^2 - 2*m*(R - m)*(q^2 - p^2))^2  [Delta < (R - 2*L)^2].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.gap_vs_coordinate_test_exact_sandwich` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L530-L582

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.gap_vs_coordinate_test_exact_sandwich (R m q p : Int)
    (hm : 0 < m) (hR : 2 * m ≤ R) (hp0 : 0 < p * p) (hpq : p * p < q * q) :
    let uNum := R * (q * q) - 2 * m * (q * q - p * p)
    let lNum := R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)
    let discQ := R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)
    (0 < uNum) ∧
    (0 < lNum) ∧
    (uNum * uNum < (q * q) * discQ) ∧
    (R * R * (q * q) * discQ < lNum * lNum) := by sorry
