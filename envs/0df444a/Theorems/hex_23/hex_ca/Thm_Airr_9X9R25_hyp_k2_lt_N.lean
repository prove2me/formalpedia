-- Prove2me | Theorems.hex_23.hex_ca.Thm_Airr_9X9R25_hyp_k2_lt_N
-- name    : Airr_9X9R25.hyp_k2_lt_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:42.591497+00:00
-- url     : https://prove2.me/theorems/23caed0e-269c-5787-b237-6dc3e8102811
-- title:
--   Hyp k2 lt N (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_k2_lt_N` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L72-L76

theorem Airr_9X9R25.hyp_k2_lt_N (d n : Nat) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    3 * d + 2 < 2 ^ d * n := by sorry
