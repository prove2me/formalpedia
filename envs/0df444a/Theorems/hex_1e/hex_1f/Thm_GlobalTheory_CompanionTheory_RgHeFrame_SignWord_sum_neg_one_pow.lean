-- Prove2me | Theorems.hex_1e.hex_1f.Thm_GlobalTheory_CompanionTheory_RgHeFrame_SignWord_sum_neg_one_pow
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.SignWord.sum_neg_one_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:47.255387+00:00
-- url     : https://prove2.me/theorems/1e1f6ef9-c23b-51da-a983-284b38430540
-- title:
--   Sign Word: sum neg one pow
-- statement:
--   The Sign Word construction uses the sum neg one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterlacingSignatureParity.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterlacingSignatureParity.lean#L34-L41

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame GlobalTheory.CompanionTheory.RgHeFrame.SignWord
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgHeFrame.SignWord.sum_neg_one_pow (n : ℕ) : ∑ p ∈ range (2 * n + 1), (-1 : ℤ) ^ p = 1 := by sorry
