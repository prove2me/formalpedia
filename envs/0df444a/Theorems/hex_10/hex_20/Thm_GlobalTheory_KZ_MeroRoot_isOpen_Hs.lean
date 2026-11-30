-- Prove2me | Theorems.hex_10.hex_20.Thm_GlobalTheory_KZ_MeroRoot_isOpen_Hs
-- name    : GlobalTheory.KZ.MeroRoot.isOpen_Hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:24.825642+00:00
-- url     : https://prove2.me/theorems/1020abd6-56a7-41cb-a76b-9c288a4ac6b3
-- title:
--   Mero Root: is Open Hs
-- statement:
--   The Mero Root construction uses the is Open Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L28-L28

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_KZ_ValAt_isOpen_Hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MeroRoot

theorem GlobalTheory.KZ.MeroRoot.isOpen_Hs : IsOpen Hs := by sorry
