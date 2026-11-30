-- Prove2me | Theorems.hex_0b.hex_cb.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_inv_diag
-- name    : GlobalTheory.CompanionTheory.AdaptedFrame.inv_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:46.545075+00:00
-- url     : https://prove2.me/theorems/0bcbd2cf-267e-413a-8b24-a3c373ea97c8
-- title:
--   Adapted Frame: inv diag
-- statement:
--   The Adapted Frame construction uses the inv diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L38-L54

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

theorem GlobalTheory.CompanionTheory.AdaptedFrame.inv_diag (U : Matrix (Fin r) (Fin r) Φ) (hU : U.BlockTriangular id)
    (hd : ∀ l, U l l ≠ 0) (l : Fin r) : U⁻¹ l l = (U l l)⁻¹ := by sorry
