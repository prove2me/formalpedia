-- Prove2me | Theorems.hex_16.hex_2b.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_range_sums
-- name    : GlobalTheory.CompanionTheory.RealCountG.DomA.range_sums
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:09.934526+00:00
-- url     : https://prove2.me/theorems/162b36f0-569c-5e5c-844d-2836b18541cb
-- title:
--   Dom A: range sums
-- statement:
--   The Dom A construction uses the range sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L231-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L231-L245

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

theorem GlobalTheory.CompanionTheory.RealCountG.DomA.range_sums (k N : ℕ) :
    ∑ i ∈ range N, (if i < k then (1 : ℤ) else 0) = ((min N k : ℕ) : ℤ) ∧
      ∑ i ∈ range N, (if i < k then (1 : ℤ) else 0) * (1 + 2 * (i : ℤ)) = ((min N k : ℕ) : ℤ) ^ 2 := by sorry
