-- Prove2me | Theorems.hex_12.hex_c3.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_revMatrix_mul_self
-- name    : GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_mul_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:37.293902+00:00
-- url     : https://prove2.me/theorems/12c3ca36-6d20-4163-89a4-f0fb5c5958ab
-- title:
--   Adapted Frame: rev Matrix mul self
-- statement:
--   The Adapted Frame construction uses the rev Matrix mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_mul_self : revMatrix Φ r * revMatrix Φ r = 1 := by sorry
