-- Prove2me | Theorems.hex_31.hex_96.Thm_Airr_9X9R25_hyp_ten_even_n_two_components
-- name    : Airr_9X9R25.hyp_ten_even_n_two_components
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:12.61084+00:00
-- url     : https://prove2.me/theorems/3196b621-e1ca-52e2-955d-9dba2880c2e7
-- title:
--   Hyp ten even n two components (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_ten_even_n_two_components` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L200-L205

theorem Airr_9X9R25.hyp_ten_even_n_two_components (w1 w2 i1 i2 n : Nat)
    (heven : n % 2 = 0)
    (hw : w2 = w1 + 1 ∨ w1 = w2 + 1)
    (hi : (i2 = i1 + 1 ∧ i1 + 1 < n) ∨ (i1 = i2 + 1 ∧ i2 + 1 < n) ∨ (i1 = 0 ∧ i2 + 1 = n) ∨ (i2 = 0 ∧ i1 + 1 = n)) :
    (w1 + i1) % 2 = (w2 + i2) % 2 := by sorry
