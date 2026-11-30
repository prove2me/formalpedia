-- Prove2me | Theorems.hex_01.hex_da.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_mul_revMatrix_apply
-- name    : GlobalTheory.CompanionTheory.AdaptedFrame.mul_revMatrix_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:23:34.33467+00:00
-- url     : https://prove2.me/theorems/01da91ef-5f99-4893-abb3-55f33eb47c14
-- title:
--   Adapted Frame: mul rev Matrix apply
-- statement:
--   The Adapted Frame construction uses the mul rev Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsReversedTriangularFrameChange.lean#L12-L14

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

theorem GlobalTheory.CompanionTheory.AdaptedFrame.mul_revMatrix_apply (A : Matrix (Fin r) (Fin r) Φ) (a b : Fin r) :
    (A * revMatrix Φ r) a b = A a (Fin.rev b) := by sorry
