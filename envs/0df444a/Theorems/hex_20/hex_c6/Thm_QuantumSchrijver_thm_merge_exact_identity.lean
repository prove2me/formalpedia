-- Prove2me | Theorems.hex_20.hex_c6.Thm_QuantumSchrijver_thm_merge_exact_identity
-- name    : QuantumSchrijver.thm_merge_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:39:12.709789+00:00
-- url     : https://prove2.me/theorems/20c632c7-49ab-54e6-94c2-24b8f97bd27b
-- title:
--   Thm merge exact identity (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_merge_exact_identity` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L46-L55

theorem QuantumSchrijver.thm_merge_exact_identity (a b R S : Int) :
    (S - a) * (S - b) * R - S * (S - (a + b)) * R = a * b * R := by sorry
