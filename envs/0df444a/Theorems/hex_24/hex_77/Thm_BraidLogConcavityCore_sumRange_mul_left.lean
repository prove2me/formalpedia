-- Prove2me | Theorems.hex_24.hex_77.Thm_BraidLogConcavityCore_sumRange_mul_left
-- name    : BraidLogConcavityCore.sumRange_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:02:15.371433+00:00
-- url     : https://prove2.me/theorems/2477a38d-b629-536c-b5bd-863e49211948
-- title:
--   Sum Range mul left (ARR-2026-5ZPFJFNXYV9PVBDN)
-- statement:
--   Formalized theorem `BraidLogConcavityCore.sumRange_mul_left` from **Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions** (`ARR-2026-5ZPFJFNXYV9PVBDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L141-L146

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.sumRange_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => c * f i) n = c * sumRange f n := by sorry
