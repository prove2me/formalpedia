-- Prove2me | Theorems.hex_21.hex_b3.Thm_GlobalTheory_CompanionTheory_RgHeFrame_hs_eq_frobenius_sq
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.hs_eq_frobenius_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:25.334272+00:00
-- url     : https://prove2.me/theorems/21b3eff9-4981-500d-9e55-dde1ead49087
-- title:
--   Rg He Frame: hs eq frobenius sq
-- statement:
--   The Rg He Frame construction uses the hs eq frobenius sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutatorCoerciveOnAnnihilator.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutatorCoerciveOnAnnihilator.lean#L10-L17

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_36.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutatorCoerciveOnAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

theorem GlobalTheory.CompanionTheory.RgHeFrame.hs_eq_frobenius_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Formalism.REAL.hs A = ‖A‖ ^ 2 := by sorry
