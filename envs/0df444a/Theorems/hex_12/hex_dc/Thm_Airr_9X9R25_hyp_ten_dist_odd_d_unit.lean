-- Prove2me | Theorems.hex_12.hex_dc.Thm_Airr_9X9R25_hyp_ten_dist_odd_d_unit
-- name    : Airr_9X9R25.hyp_ten_dist_odd_d_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:30.245886+00:00
-- url     : https://prove2.me/theorems/12dcf876-d728-5d00-9f2b-973ab3ee2f0a
-- title:
--   Hyp ten dist odd d unit (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_ten_dist_odd_d_unit` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L219-L242

theorem Airr_9X9R25.hyp_ten_dist_odd_d_unit (d j c : Int)
    (h : (d - 2 * j) * c = -1) :
    ((d - 2 * j = 1 ∧ c = -1) ∨ (d - 2 * j = -1 ∧ c = 1)) := by sorry
