-- Prove2me | Theorems.hex_1a.hex_76.Thm_BN_CP_Pair_weightedLaplacian_sum_apply_of_ne
-- name    : BN.CP.Pair.weightedLaplacian_sum_apply_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:28.178357+00:00
-- url     : https://prove2.me/theorems/1a767f39-7691-505a-9eae-c0677cf58fe1
-- title:
--   Pair: weighted Laplacian sum apply of ne
-- statement:
--   The Pair construction uses the weighted Laplacian sum apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L296-L304
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L296-L304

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

theorem BN.CP.Pair.weightedLaplacian_sum_apply_of_ne (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (ℓ : n → n → ℝ) {i j : n} (hij : i ≠ j)
    (hmiss : ∀ p ∈ s, ({p.1, p.2} : Set n) ≠ {i, j}) :
    (∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) i j = 0 := by sorry

alias «BN».«weightedLaplacian_sum_apply_of_ne» := BN.CP.Pair.weightedLaplacian_sum_apply_of_ne
