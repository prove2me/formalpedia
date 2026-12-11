-- Prove2me | Theorems.hex_12.hex_dc.Thm_QuantumCloningEstimation_cloning_estimation_surplus_and_quadratic_speedup
-- name    : QuantumCloningEstimation.cloning_estimation_surplus_and_quadratic_speedup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:29.714076+00:00
-- url     : https://prove2.me/theorems/12dcf514-c084-5f52-8f64-6d9f76857991
-- title:
--   Cloning estimation surplus and quadratic speedup: Theorem 26 (Thm 6.1): Non-circular explicit quadratic-vs-linear asymptotic
-- statement:
--   Theorem 26 (Thm 6.1): Non-circular explicit quadratic-vs-linear asymptotic
--       infidelity threshold: for every d >= 2, C >= 1, and N >= C + d + 1,
--       C / N^2 < (d - 1) / (N + d) (i.e. C*(N + d) < (d - 1)*N^2), alongside the
--       strict Keyl-Werner universal N -> M cloning-to-estimation surplus N*(d - 1) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.cloning_estimation_surplus_and_quadratic_speedup` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L371-L394

theorem QuantumCloningEstimation.cloning_estimation_surplus_and_quadratic_speedup (d N M C : Int)
    (hd : 2 ≤ d) (hC : 1 ≤ C) (hN : C + d + 1 ≤ N) :
    ((M * (N + 1) + N * (d - 1)) - M * (N + 1) = N * (d - 1)) ∧
    (0 < N * (d - 1)) ∧
    (C * (N + d) < (d - 1) * (N * N)) := by sorry
