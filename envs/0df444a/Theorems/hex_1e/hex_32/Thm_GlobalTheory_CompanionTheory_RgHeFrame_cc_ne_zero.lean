-- Prove2me | Theorems.hex_1e.hex_32.Thm_GlobalTheory_CompanionTheory_RgHeFrame_cc_ne_zero
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.cc_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:23.592244+00:00
-- url     : https://prove2.me/theorems/1e327ad4-6a24-5f42-8941-f303489cb053
-- title:
--   Rg He Frame: cc ne zero
-- statement:
--   The Rg He Frame construction uses the cc ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryInterlacingRealization.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryInterlacingRealization.lean#L67-L72

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentityStatement
import Definitions.hex_5a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionOffDiagonalIdentityStatement
import Definitions.hex_13.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentityStatement
import Definitions.hex_f7.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryInterlacingRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgHeFrame.cc_ne_zero {d : Fin (n + 1) → ℝ} {d' : Fin n → ℝ} {i : Fin (n + 1)} {b : Bool}
    (h : 0 < sg b * pfD d d' i) : cc d d' i ≠ 0 := by sorry
