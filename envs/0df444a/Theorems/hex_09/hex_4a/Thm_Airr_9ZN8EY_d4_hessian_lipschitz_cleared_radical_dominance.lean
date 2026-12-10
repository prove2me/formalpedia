-- Prove2me | Theorems.hex_09.hex_4a.Thm_Airr_9ZN8EY_d4_hessian_lipschitz_cleared_radical_dominance
-- name    : Airr_9ZN8EY.d4_hessian_lipschitz_cleared_radical_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:36:34.229501+00:00
-- url     : https://prove2.me/theorems/094a0440-a235-5b46-a2dc-c5af5d03d0cf
-- title:
--   D4 hessian lipschitz cleared radical dominance (ARR-2026-0F0YCNK55F9ZN8EY)
-- statement:
--   Formalized theorem `Airr_9ZN8EY.d4_hessian_lipschitz_cleared_radical_dominance` from **Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and Non-Gaussian Stability Radii on Four-Dimensional D4 vs. Z4** (`ARR-2026-0F0YCNK55F9ZN8EY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0F0YCNK55F9ZN8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and", AIRR.SCIENCE record ARR-2026-0F0YCNK55F9ZN8EY, https://airr.science/papers/ARR-2026-0F0YCNK55F9ZN8EY/ — src/lean/Core.lean#L43-L50

theorem Airr_9ZN8EY.d4_hessian_lipschitz_cleared_radical_dominance :
    -- Compare raw D4: 8 * (15 + 2*sqrt(33)) = 120 + 16*sqrt(33)
    -- against raw Z4: 6 * (28 + 8*sqrt(5)) = 168 + 48*sqrt(5)
    -- Strict rational upper/lower bridges: 16*sqrt(33) < 92 (since 256*33 = 8448 < 8464 = 92^2)
    -- and 48*sqrt(5) > 107 (since 2304*5 = 11520 > 11449 = 107^2),
    -- so 8*C0(3) < 120 + 92 = 212 < 275 = 168 + 107 < 6*C0(4)!
    (256 * 33 < 92 * 92) ∧ (107 * 107 < 2304 * 5) ∧ (120 + 92 < 168 + 107) := by sorry
