-- Prove2me | Theorems.hex_19.hex_3a.Thm_GlobalTheory_KZ_ValAt_isOpen_Hs
-- name    : GlobalTheory.KZ.ValAt.isOpen_Hs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:10.628658+00:00
-- url     : https://prove2.me/theorems/193a89b0-a7d8-409a-9964-5f604ad321bd
-- title:
--   Val At: is Open Hs
-- statement:
--   The Val At construction uses the is Open Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L10-L10

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_88.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ValAt

theorem GlobalTheory.KZ.ValAt.isOpen_Hs : IsOpen Hs := by sorry
