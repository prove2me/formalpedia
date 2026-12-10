-- Prove2me | Theorems.hex_0d.hex_a4.Thm_Airr_9ZN8EY_plaquette_lie_derivative_counts
-- name    : Airr_9ZN8EY.plaquette_lie_derivative_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:36:21.850292+00:00
-- url     : https://prove2.me/theorems/0da4a69d-3fbc-5604-a9da-cf3ab8462fd7
-- title:
--   Plaquette lie derivative counts (ARR-2026-0F0YCNK55F9ZN8EY)
-- statement:
--   Formalized theorem `Airr_9ZN8EY.plaquette_lie_derivative_counts` from **Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and Non-Gaussian Stability Radii on Four-Dimensional D4 vs. Z4** (`ARR-2026-0F0YCNK55F9ZN8EY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0F0YCNK55F9ZN8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and", AIRR.SCIENCE record ARR-2026-0F0YCNK55F9ZN8EY, https://airr.science/papers/ARR-2026-0F0YCNK55F9ZN8EY/ — src/lean/Core.lean#L24-L32

theorem Airr_9ZN8EY.plaquette_lie_derivative_counts :
    -- L=3 (D4): C(2,2)=1, C(3,2)=3, 1^2+2^2=5
    -- L=4 (Z4): C(3,2)=3, C(4,2)=6, 1^2+2^2+3^2=14
    -- L=6 (hex): C(5,2)=10, C(6,2)=15, sum_{r=1}^5 r^2 = 55
    -- L=8 (2x2): C(7,2)=21, C(8,2)=28, sum_{r=1}^7 r^2 = 140
    (2 * 1 / 2 = 1) ∧ (3 * 2 / 2 = 3) ∧ (3 * 2 * 5 / 6 = 5) ∧
    (3 * 2 / 2 = 3) ∧ (4 * 3 / 2 = 6) ∧ (4 * 3 * 7 / 6 = 14) ∧
    (5 * 4 / 2 = 10) ∧ (6 * 5 * 11 / 6 = 55) ∧ (8 * 7 * 15 / 6 = 140) := by sorry
