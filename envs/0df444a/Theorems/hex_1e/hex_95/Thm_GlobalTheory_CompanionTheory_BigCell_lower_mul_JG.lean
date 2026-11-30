-- Prove2me | Theorems.hex_1e.hex_95.Thm_GlobalTheory_CompanionTheory_BigCell_lower_mul_JG
-- name    : GlobalTheory.CompanionTheory.BigCell.lower_mul_JG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:21:05.681846+00:00
-- url     : https://prove2.me/theorems/1e953b9f-b7d7-54ec-a974-ffd7cbe1a823
-- title:
--   Big Cell: lower mul JG
-- statement:
--   The Big Cell construction uses the lower mul JG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerMulJG.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerMulJG.lean#L26-L32

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_9e.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLowG
import Definitions.hex_e3.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerMulJG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.BigCell.lower_mul_JG (y : GR n) :
    (mR (y * JG)).toBlocks₂₁ = -(mR y).toBlocks₂₂ := by sorry
