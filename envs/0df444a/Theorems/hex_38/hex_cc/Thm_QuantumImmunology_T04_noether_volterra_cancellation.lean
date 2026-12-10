-- Prove2me | Theorems.hex_38.hex_cc.Thm_QuantumImmunology_T04_noether_volterra_cancellation
-- name    : QuantumImmunology.T04_noether_volterra_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:19:42.530863+00:00
-- url     : https://prove2.me/theorems/38cc573a-b109-594e-84a5-883dcc6dacfd
-- title:
--   T04 noether volterra cancellation: T04: Exact Noether-Volterra bipartite log-determinant cancellation for ALL d >= 2:
-- statement:
--   T04: Exact Noether-Volterra bipartite log-determinant cancellation for ALL d >= 2:
--       beta * (alpha * (1 - d * A)) + alpha * (-beta * (1 - d * A)) = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T04_noether_volterra_cancellation` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L65-L70

theorem QuantumImmunology.T04_noether_volterra_cancellation (alpha beta d A : Int) :
    beta * (alpha * (1 - d * A)) + alpha * (-(beta * (1 - d * A))) = 0 := by sorry
