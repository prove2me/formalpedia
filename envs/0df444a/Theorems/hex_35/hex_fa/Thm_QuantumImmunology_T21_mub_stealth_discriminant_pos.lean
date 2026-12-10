-- Prove2me | Theorems.hex_35.hex_fa.Thm_QuantumImmunology_T21_mub_stealth_discriminant_pos
-- name    : QuantumImmunology.T21_mub_stealth_discriminant_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:22:17.399878+00:00
-- url     : https://prove2.me/theorems/35faac5b-631b-54ca-b723-0b7f5e8a5807
-- title:
--   T21 mub stealth discriminant pos: T21: Exact MUB stealth quadratic discriminant positivity:
-- statement:
--   T21: Exact MUB stealth quadratic discriminant positivity:
--       (alpha - g)^2 * d + 4 * alpha * g > 0 for alpha > 0, g > 0, d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T21_mub_stealth_discriminant_pos` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L304-L311

theorem QuantumImmunology.T21_mub_stealth_discriminant_pos (alpha g d : Int)
    (ha : 0 < alpha) (hg : 0 < g) (hd : 2 ≤ d) :
    0 < (alpha - g) * (alpha - g) * d + 4 * (alpha * g) := by sorry
