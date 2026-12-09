-- Prove2me | Theorems.hex_3d.hex_16.Thm_FrontierF132_odd_cycle_block_det
-- name    : FrontierF132.odd_cycle_block_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T00:57:19.120974+00:00
-- url     : https://prove2.me/theorems/3d16aeb7-914d-5a8a-9053-8581f73e2012
-- title:
--   Odd cycle block det: 14. Exact 2x2 determinant sign invariant for odd cycle block [[0,1],[m(m+1),-(2m+1)]]
-- statement:
--   14. Exact 2x2 determinant sign invariant for odd cycle block [[0,1],[m(m+1),-(2m+1)]].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF132.odd_cycle_block_det` from `src/lean/CycleTorusDistanceSNFCore.lean` (`ARR-2026-1QX6JK9YYX952ACV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Unimodular Reduction and Exact Integral Smith Normal Forms of Distance Matrices on Arbitrary Cycle Tori and Unified Tree-Cycle-Hamming Products", AIRR.SCIENCE record ARR-2026-1QX6JK9YYX952ACV, https://airr.science/papers/ARR-2026-1QX6JK9YYX952ACV/ â€” src/lean/CycleTorusDistanceSNFCore.lean#L144-L147

theorem FrontierF132.odd_cycle_block_det (m : Int) :
    0 * (-(2 * m + 1)) - 1 * (m * (m + 1)) = -(m * (m + 1)) := by sorry
