-- Prove2me | Theorems.hex_26.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_BigCell_dense_bigCell___7c41b9209275
-- name    : P2M_GlobalTheory_CompanionTheory_BigCell_dense_bigCell___7c41b9209275
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:08:08.862124+00:00
-- url     : https://prove2.me/theorems/2643a1d7-ca1e-5d6e-88ff-284251a6594f
-- title:
--   P2 M Global Theory Companion Theory Big Cell dense big Cell   7c41b9209275: P2 M Global Theory Companion Theory Big Cell dense big Cell   7c41b9209275
-- statement:
--   The P2 M Global Theory Companion Theory Big Cell dense big Cell   7c41b9209275 construction uses the P2 M Global Theory Companion Theory Big Cell dense big Cell   7c41b9209275 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerMulJG.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowerMulJG.lean#L34-L46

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

theorem P2M_GlobalTheory_CompanionTheory_BigCell_dense_bigCell___7c41b9209275 : ∀ n : ℕ, Dense {y : GR n | ((mR y).toBlocks₂₂).det ≠ 0} := by sorry

alias «GlobalTheory».«CompanionTheory».«BigCell».«dense_bigCell₂₂» := P2M_GlobalTheory_CompanionTheory_BigCell_dense_bigCell___7c41b9209275
