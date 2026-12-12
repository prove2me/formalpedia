-- Prove2me | Theorems.hex_18.hex_2a.Thm_BraidLogConcavityCore_corner_sync_of_diff_bound
-- name    : BraidLogConcavityCore.corner_sync_of_diff_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:03:31.836505+00:00
-- url     : https://prove2.me/theorems/182a6956-ff31-5645-af05-d74ced656e1c
-- title:
--   Corner sync of diff bound: Exact corner reduction: since `ap <= P < P + 1` and `bm >= 0`, the ramp bound at `k = P - 1`
-- statement:
--   Exact corner reduction: since `ap <= P < P + 1` and `bm >= 0`, the ramp bound at `k = P - 1`
--       automatically implies corner synchronization `2*P*b >= (P-1)*bp + ap*bm`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.corner_sync_of_diff_bound` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L73-L86

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.corner_sync_of_diff_bound (P ap bm b bp : Int)
    (hap : ap ≤ P) (hbm : 0 ≤ bm)
    (hdiff : (P - 1) * (bp - b) ≤ (P + 1) * (b - bm)) :
    (P - 1) * bp + ap * bm ≤ 2 * P * b := by sorry
