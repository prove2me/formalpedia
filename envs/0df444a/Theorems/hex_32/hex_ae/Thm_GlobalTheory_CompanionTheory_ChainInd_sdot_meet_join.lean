-- Prove2me | Theorems.hex_32.hex_ae.Thm_GlobalTheory_CompanionTheory_ChainInd_sdot_meet_join
-- name    : GlobalTheory.CompanionTheory.ChainInd.sdot_meet_join
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:01:50.921739+00:00
-- url     : https://prove2.me/theorems/32aede97-b4be-5ede-96d7-c049b45546dd
-- title:
--   Chain Ind: sdot meet join
-- statement:
--   The Chain Ind construction uses the sdot meet join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L202-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L202-L207

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.ChainInd.sdot_meet_join (e e' : Fin m → SignType) (a : Fin m → ℝ) :
    sdot e a + sdot e' a = sdot (sMeet e e') a + sdot (sJoin e e') a := by sorry
