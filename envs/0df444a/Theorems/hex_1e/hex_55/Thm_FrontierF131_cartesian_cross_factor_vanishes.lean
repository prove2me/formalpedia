-- Prove2me | Theorems.hex_1e.hex_55.Thm_FrontierF131_cartesian_cross_factor_vanishes
-- name    : FrontierF131.cartesian_cross_factor_vanishes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:08.571514+00:00
-- url     : https://prove2.me/theorems/1e553ff9-5d9c-572e-966a-11fb40ab769c
-- title:
--   Cartesian cross factor vanishes: 2. Exact shifted diagonal-block decomposition separating factor 1 and factor 2 coordinates
-- statement:
--   2. Exact shifted diagonal-block decomposition separating factor 1 and factor 2 coordinates
--       inside the universal Cartesian arrow core.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.cartesian_cross_factor_vanishes` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L18-L22

theorem FrontierF131.cartesian_cross_factor_vanishes (a0 ai b0 bj : Int) :
    ((ai + b0) - (a0 + b0)) - ((ai + bj) - (a0 + bj)) = 0 := by sorry
