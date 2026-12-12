-- Prove2me | Theorems.hex_2b.hex_20.Thm_BraidLogConcavityCore_corner_strict_lc
-- name    : BraidLogConcavityCore.corner_strict_lc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:01:01.515222+00:00
-- url     : https://prove2.me/theorems/2b2069ab-f28e-5ef1-9102-d3aacc633910
-- title:
--   Corner strict lc (ARR-2026-5ZPFJFNXYV9PVBDN)
-- statement:
--   Formalized theorem `BraidLogConcavityCore.corner_strict_lc` from **Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions** (`ARR-2026-5ZPFJFNXYV9PVBDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L54-L60

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.corner_strict_lc (P ap : Int) (hP : 1 ≤ P) (hap : ap ≤ P) :
    (P - 1) * ap < P ^ 2 := by sorry
