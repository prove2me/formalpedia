-- Prove2me | Theorems.hex_1d.hex_f7.Thm_GlobalTheory_KZ_hs_isOpen
-- name    : GlobalTheory.KZ.hs_isOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:28.713907+00:00
-- url     : https://prove2.me/theorems/1df771cc-e6a3-5258-9541-03e8c166b00f
-- title:
--   KZ: hs is Open
-- statement:
--   The KZ construction uses the hs is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlane.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlane.lean#L8-L8

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_97.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlane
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
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.hs_isOpen : IsOpen Hs := by sorry
