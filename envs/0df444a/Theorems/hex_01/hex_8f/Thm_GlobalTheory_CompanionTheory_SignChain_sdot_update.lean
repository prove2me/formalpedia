-- Prove2me | Theorems.hex_01.hex_8f.Thm_GlobalTheory_CompanionTheory_SignChain_sdot_update
-- name    : GlobalTheory.CompanionTheory.SignChain.sdot_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:34.814727+00:00
-- url     : https://prove2.me/theorems/018f754f-2af7-5b55-a421-2cff319ceeab
-- title:
--   Sign Chain: sdot update
-- statement:
--   The Sign Chain construction uses the sdot update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L113-L122

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.sdot_update (e : Fin m → SignType) (a : Fin m → ℝ) (i : Fin m) (w : SignType) :
    sdot (Function.update e i w) a = sdot e a + ((w : ℝ) * a i - (e i : ℝ) * a i) := by sorry
