-- Prove2me | Theorems.hex_2a.hex_04.Thm_P2M_GlobalTheory_PsType_ev_one__c0d3667be33f
-- name    : P2M_GlobalTheory_PsType_ev_one__c0d3667be33f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:35.340631+00:00
-- url     : https://prove2.me/theorems/2a04094b-dfdf-46f9-856a-54036d0a93c5
-- title:
--   P2 M Global Theory Ps Type ev one  c0d3667be33f: P2 M Global Theory Ps Type ev one  c0d3667be33f
-- statement:
--   The P2 M Global Theory Ps Type ev one  c0d3667be33f construction uses the P2 M Global Theory Ps Type ev one  c0d3667be33f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L14-L16

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_PsType_ev_one__c0d3667be33f (χ : kˣ →* ℂˣ) : ev χ (1 : k) = 1 := by sorry

alias «GlobalTheory».«PsType».«ev_one'» := P2M_GlobalTheory_PsType_ev_one__c0d3667be33f
