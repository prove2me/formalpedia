-- Prove2me | Theorems.hex_21.hex_ea.Thm_BraidLogConcavityCore_pick_case_one_axis
-- name    : BraidLogConcavityCore.pick_case_one_axis
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:01:40.051893+00:00
-- url     : https://prove2.me/theorems/21eafef7-a078-591b-98ad-cfb86d2f69da
-- title:
--   Pick case one axis (ARR-2026-5ZPFJFNXYV9PVBDN)
-- statement:
--   Formalized theorem `BraidLogConcavityCore.pick_case_one_axis` from **Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions** (`ARR-2026-5ZPFJFNXYV9PVBDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L102-L104

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.pick_case_one_axis (k ak g : Int) (hg : 1 ≤ g) :
    k * ak ≤ (k - 1) * (ak - 1) + (ak - 1) + (k - 1) + g + 2 := by sorry
