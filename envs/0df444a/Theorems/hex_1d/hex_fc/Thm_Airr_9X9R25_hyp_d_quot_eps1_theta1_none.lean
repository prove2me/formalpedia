-- Prove2me | Theorems.hex_1d.hex_fc.Thm_Airr_9X9R25_hyp_d_quot_eps1_theta1_none
-- name    : Airr_9X9R25.hyp_d_quot_eps1_theta1_none
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:29:12.344303+00:00
-- url     : https://prove2.me/theorems/1dfcacb3-196c-5dd6-80d6-b49ecedfb87d
-- title:
--   Hyp d quot eps1 theta1 none (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_d_quot_eps1_theta1_none` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L159-L165

theorem Airr_9X9R25.hyp_d_quot_eps1_theta1_none (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    (a - 1) * (2 * (2 ^ d * n) - 2 - 2 * d) ≠ a * (2 ^ d * n) := by sorry
