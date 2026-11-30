-- Prove2me | Theorems.hex_1d.hex_f7.Thm_GlobalTheory_K5_OnDVR_isDVR_On
-- name    : GlobalTheory.K5.OnDVR.isDVR_On
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:41.525442+00:00
-- url     : https://prove2.me/theorems/1df7243d-97ca-44c3-bb2e-81e4e421ce50
-- title:
--   On DVR: is DVR On
-- statement:
--   The On DVR construction uses the is DVR On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L249-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L249-L272

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.OnDVR.isDVR_On : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
    ∃ _ : IsDomain (On p n), IsDiscreteValuationRing (On p n) ∧ Irreducible (xn p n - 1) := by sorry
