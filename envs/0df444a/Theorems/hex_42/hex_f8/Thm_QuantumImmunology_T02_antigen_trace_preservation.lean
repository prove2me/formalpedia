-- Prove2me | Theorems.hex_42.hex_f8.Thm_QuantumImmunology_T02_antigen_trace_preservation
-- name    : QuantumImmunology.T02_antigen_trace_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:19:30.397338+00:00
-- url     : https://prove2.me/theorems/42f81623-2e94-5fa0-b11a-0e2beb516d56
-- title:
--   T02 antigen trace preservation: T02: Exact trace preservation of antigenic escape on Tr(sigma) = 1
-- statement:
--   T02: Exact trace preservation of antigenic escape on Tr(sigma) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T02_antigen_trace_preservation` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L49-L53

theorem QuantumImmunology.T02_antigen_trace_preservation (beta aff tr_sig : Int) (h : tr_sig = 1) :
    -(beta * aff) + beta * aff * tr_sig = 0 := by sorry
