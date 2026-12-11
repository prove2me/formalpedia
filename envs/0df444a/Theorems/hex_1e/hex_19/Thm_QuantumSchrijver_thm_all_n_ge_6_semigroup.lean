-- Prove2me | Theorems.hex_1e.hex_19.Thm_QuantumSchrijver_thm_all_n_ge_6_semigroup
-- name    : QuantumSchrijver.thm_all_n_ge_6_semigroup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:40:18.831755+00:00
-- url     : https://prove2.me/theorems/1e19b491-f3e3-592d-8562-b8048ec56fec
-- title:
--   Thm all n ge 6 semigroup (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_all_n_ge_6_semigroup` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L295-L303

theorem QuantumSchrijver.thm_all_n_ge_6_semigroup : ∀ n : Nat, 6 ≤ n →
    ∃ a b c d : Nat, 4 * a + 6 * b + 7 * c + 9 * d = n := by sorry
