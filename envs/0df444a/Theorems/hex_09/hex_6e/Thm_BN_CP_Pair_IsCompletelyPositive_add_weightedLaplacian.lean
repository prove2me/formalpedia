-- Prove2me | Theorems.hex_09.hex_6e.Thm_BN_CP_Pair_IsCompletelyPositive_add_weightedLaplacian
-- name    : BN.CP.Pair.IsCompletelyPositive.add_weightedLaplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:32.461753+00:00
-- url     : https://prove2.me/theorems/096e4cd0-1d92-5a93-a4a2-1a85bbc73ac1
-- title:
--   Is Completely Positive: add weighted Laplacian
-- statement:
--   **CP11.** Corollary `cor:laplacian`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L338-L352
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L338-L352

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]

theorem BN.CP.Pair.IsCompletelyPositive.add_weightedLaplacian {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) {ℓ : n → n → ℝ} (hℓ : ∀ i j, i < j → 0 ≤ ℓ i j)
    (hCL : ∀ i j, 0 ≤ (C + weightedLaplacian ℓ) i j) :
    IsCompletelyPositive (C + weightedLaplacian ℓ) := by sorry

alias «BN».«IsCompletelyPositive».«add_weightedLaplacian» := BN.CP.Pair.IsCompletelyPositive.add_weightedLaplacian
