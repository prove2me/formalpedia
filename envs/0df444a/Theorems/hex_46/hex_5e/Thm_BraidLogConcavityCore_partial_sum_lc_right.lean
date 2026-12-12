-- Prove2me | Theorems.hex_46.hex_5e.Thm_BraidLogConcavityCore_partial_sum_lc_right
-- name    : BraidLogConcavityCore.partial_sum_lc_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:03:08.54756+00:00
-- url     : https://prove2.me/theorems/465ec576-8109-5732-9afa-d1e627f638b6
-- title:
--   Partial sum lc right: Right-side (falling) partial-sum log-concavity: if `0 <= gp <= g` and `0 <= Sm`,
-- statement:
--   Right-side (falling) partial-sum log-concavity: if `0 <= gp <= g` and `0 <= Sm`,
--       then `(Sm + g)^2 >= Sm * (Sm + g + gp)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.partial_sum_lc_right` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L284-L293

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.partial_sum_lc_right (Sm g gp : Int) (hSm : 0 ≤ Sm) (hg : 0 ≤ g) (hdec : gp ≤ g) :
    Sm * (Sm + g + gp) ≤ (Sm + g) ^ 2 := by sorry
