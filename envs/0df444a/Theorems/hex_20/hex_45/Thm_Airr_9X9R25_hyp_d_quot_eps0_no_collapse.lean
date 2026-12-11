-- Prove2me | Theorems.hex_20.hex_45.Thm_Airr_9X9R25_hyp_d_quot_eps0_no_collapse
-- name    : Airr_9X9R25.hyp_d_quot_eps0_no_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:54.762312+00:00
-- url     : https://prove2.me/theorems/2045f10e-84bd-592c-bd34-5ae41afae185
-- title:
--   Hyp d quot eps0 no collapse (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_d_quot_eps0_no_collapse` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L122-L127

theorem Airr_9X9R25.hyp_d_quot_eps0_no_collapse (a d n k : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n)
    (hk : k ≤ 3 * d + 2) :
    2 * (a - 1) * (2 * (2 ^ d * n) - 2 - k) ≠ a * (2 ^ d * n) := by sorry
