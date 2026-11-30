-- Prove2me | Theorems.hex_03.hex_ca.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_sum_max_eq
-- name    : GlobalTheory.CompanionTheory.RealCountG.DomA.sum_max_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:17.322127+00:00
-- url     : https://prove2.me/theorems/03ca46e1-8447-59ba-acce-cf832a9a2637
-- title:
--   Dom A: sum max eq
-- statement:
--   The Dom A construction uses the sum max eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L247-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L247-L264

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.DomA
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.DomA.sum_max_eq (k : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, max 0 (wk k a - wk k b) = ∑ a : Fin n, wk k a * ((n : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)) := by sorry
