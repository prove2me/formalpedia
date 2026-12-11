-- Prove2me | Theorems.hex_11.hex_46.Thm_QuantumSchrijver_thm_q3_f3_schur_lower_bound
-- name    : QuantumSchrijver.thm_q3_f3_schur_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:41:59.095091+00:00
-- url     : https://prove2.me/theorems/11462f53-3ced-59f5-949b-2e7055013ca2
-- title:
--   Thm q3 f3 schur lower bound (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_q3_f3_schur_lower_bound` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L447-L452

theorem QuantumSchrijver.thm_q3_f3_schur_lower_bound (a b c S : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = S) :
    S * (S * S) - S * (a * b + b * c + c * a) ≤
      3 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by sorry
