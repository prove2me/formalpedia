-- Prove2me | Theorems.hex_28.hex_49.Thm_ParityEntropyCodeV3_lsi_exact_cancellation_algebra
-- name    : ParityEntropyCodeV3.lsi_exact_cancellation_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:16.432385+00:00
-- url     : https://prove2.me/theorems/2849de18-c333-53e4-bcd5-81699fd53a4f
-- title:
--   Lsi exact cancellation algebra: (2.1) Exact conditional-variance ratio and (1+|t|)-cancellation algebra:
-- statement:
--   (2.1) Exact conditional-variance ratio and (1+|t|)-cancellation algebra:
--       On every conditional pair {x, x ^^^ e_i}, conditional weights are ((q+p)/(2q), (q-p)/(2q)),
--       so 4 * q^2 * Var_{mu_t}(g | x_{-i}) = (q^2 - p^2) * (g1 - g2)^2 = 4 * (q^2 - p^2) * Var_u(g | x_{-i}).
--       Multiplying Holley-Stroock's upper factor (q + |p|)/q by q^2 / (q^2 - p^2) cancels (q + |p|)
--       identically: (q + |p|) * (q - |p|) = q^2 - p^2, giving rho_LSI(mu_t, rho) >= m * (1 - |t|).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.lsi_exact_cancellation_algebra` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L603-L615

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.lsi_exact_cancellation_algebra (q p g1 g2 : Int) (hp : 0 ≤ p) (hpq : p < q) :
    ((q + p) * (q - p) * (g1 - g2) * (g1 - g2) = (q * q - p * p) * ((g1 - g2) * (g1 - g2))) ∧
    ((q + p) * (q - p) = q * q - p * p) ∧
    (0 < q - p) ∧
    (q * (q - p) ≤ (q + p) * (q - p)) := by sorry
