-- Prove2me | Theorems.hex_35.hex_89.Thm_P2M_GlobalTheory_T_isIso_incl_last__c01e891625d5
-- name    : P2M_GlobalTheory_T_isIso_incl_last__c01e891625d5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:03:37.439659+00:00
-- url     : https://prove2.me/theorems/3589e84d-1331-5438-8723-da76cd204679
-- title:
--   P2 M Global Theory T is Iso incl last  c01e891625d5: P2 M Global Theory T is Iso incl last  c01e891625d5
-- statement:
--   The P2 M Global Theory T is Iso incl last  c01e891625d5 construction uses the P2 M Global Theory T is Iso incl last  c01e891625d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoInclLastStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoInclLastStatement.lean#L12-L13

import Mathlib
import Definitions.hex_5e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLast
import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isIso_incl_last__c01e891625d5 : ∀ (ι : Type) [Fintype ι] (N : ℕ) (τ : ι), IsIso (incl ι N τ (Fin.last N)) := by sorry

alias «GlobalTheory».«T».«isIso_incl_last'» := P2M_GlobalTheory_T_isIso_incl_last__c01e891625d5
