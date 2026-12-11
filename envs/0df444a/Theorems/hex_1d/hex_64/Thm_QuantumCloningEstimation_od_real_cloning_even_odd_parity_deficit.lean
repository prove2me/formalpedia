-- Prove2me | Theorems.hex_1d.hex_64.Thm_QuantumCloningEstimation_od_real_cloning_even_odd_parity_deficit
-- name    : QuantumCloningEstimation.od_real_cloning_even_odd_parity_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:09:22.994868+00:00
-- url     : https://prove2.me/theorems/1d644345-885d-5f0f-96ad-5e33adad7182
-- title:
--   Od real cloning even odd parity deficit: Theorem 8 (Thm 3.1a): Strict even-odd parity deficit for O(d) real-state cloning:
-- statement:
--   Theorem 8 (Thm 3.1a): Strict even-odd parity deficit for O(d) real-state cloning:
--       for every even M >= 2 and d >= 2, the even-branch eigenvalue lies strictly below
--       the odd-branch envelope 2*M + d - 1, verified by exact squared gap 4*(d - 1) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.od_real_cloning_even_odd_parity_deficit` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L130-L136

theorem QuantumCloningEstimation.od_real_cloning_even_odd_parity_deficit (d M : Int) (hd : 2 ≤ d) :
    (2 * M + d) * (2 * M + d) - ((2 * M + d - 2) * (2 * M + d - 2) + 8 * M) = 4 * (d - 1) ∧
    0 < 4 * (d - 1) := by sorry
