-- Prove2me | Theorems.hex_42.hex_a4.Thm_Airr_9X9R25_hyp_ten_bipartite_parity
-- name    : Airr_9X9R25.hyp_ten_bipartite_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:06.411711+00:00
-- url     : https://prove2.me/theorems/42a42e78-72d9-5368-873c-f07f87e78aff
-- title:
--   Hyp ten bipartite parity (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_ten_bipartite_parity` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L196-L198

theorem Airr_9X9R25.hyp_ten_bipartite_parity (w1 w2 : Nat) (hw : w2 = w1 + 1 ∨ w1 = w2 + 1) :
    w1 % 2 ≠ w2 % 2 := by sorry
