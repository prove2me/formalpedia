-- Prove2me | Theorems.hex_3d.hex_f0.Thm_FrontierF131_mixed_hamming_det_d2
-- name    : FrontierF131.mixed_hamming_det_d2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:26.222468+00:00
-- url     : https://prove2.me/theorems/3df0e2ef-beb9-59ff-bd97-1091041568c5
-- title:
--   Mixed hamming det d2: 5. Exact 2-factor bordered Hamming determinant identity:
-- statement:
--   5. Exact 2-factor bordered Hamming determinant identity:
--       det([[0,1,1],[q1-1,-q1,0],[q2-1,0,-q2]]) = (q1 - 1) * q2 + q1 * (q2 - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.mixed_hamming_det_d2` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L37-L43

theorem FrontierF131.mixed_hamming_det_d2 (q1 q2 : Int) :
    0 - 1 * ((q1 - 1) * (-q2) - 0) + 1 * (0 - (-q1) * (q2 - 1)) =
      (q1 - 1) * q2 + q1 * (q2 - 1) := by sorry
