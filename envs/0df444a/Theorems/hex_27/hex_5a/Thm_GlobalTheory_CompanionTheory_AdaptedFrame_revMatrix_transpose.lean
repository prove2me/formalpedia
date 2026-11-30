-- Prove2me | Theorems.hex_27.hex_5a.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_revMatrix_transpose
-- name    : GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:46.994004+00:00
-- url     : https://prove2.me/theorems/275a738e-3617-4765-8c3b-c51b2db0a586
-- title:
--   Adapted Frame: rev Matrix transpose
-- statement:
--   The Adapted Frame construction uses the rev Matrix transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L29-L36

import Mathlib
import Definitions.hex_72.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdaptedFrame
variable {Φ : Type} [Field Φ] {r : ℕ}

theorem GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_transpose : (revMatrix Φ r)ᵀ = revMatrix Φ r := by sorry
