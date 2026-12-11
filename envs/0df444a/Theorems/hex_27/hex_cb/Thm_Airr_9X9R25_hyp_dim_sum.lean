-- Prove2me | Theorems.hex_27.hex_cb.Thm_Airr_9X9R25_hyp_dim_sum
-- name    : Airr_9X9R25.hyp_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:36.746968+00:00
-- url     : https://prove2.me/theorems/27cb382d-58a7-5668-b111-3bbb08c59ef0
-- title:
--   Hyp dim sum (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_dim_sum` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L66-L70

theorem Airr_9X9R25.hyp_dim_sum (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    17 ≤ a + 2 ^ d * n := by sorry
