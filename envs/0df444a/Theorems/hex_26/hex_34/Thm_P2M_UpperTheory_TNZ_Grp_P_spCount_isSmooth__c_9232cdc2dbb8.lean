-- Prove2me | Theorems.hex_26.hex_34.Thm_P2M_UpperTheory_TNZ_Grp_P_spCount_isSmooth__c_9232cdc2dbb8
-- name    : P2M_UpperTheory_TNZ_Grp_P_spCount_isSmooth__c_9232cdc2dbb8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:34:09.394429+00:00
-- url     : https://prove2.me/theorems/26344677-3ae1-57b1-989c-07b696f42315
-- title:
--   P2 M Upper Theory TNZ Grp P sp Count is Smooth  c 9232cdc2dbb8: P2 M Upper Theory TNZ Grp P sp Count is Smooth  c 9232cdc2dbb8
-- statement:
--   The P2 M Upper Theory TNZ Grp P sp Count is Smooth  c 9232cdc2dbb8 construction uses the P2 M Upper Theory TNZ Grp P sp Count is Smooth  c 9232cdc2dbb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L193-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L193-L199

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}

theorem P2M_UpperTheory_TNZ_Grp_P_spCount_isSmooth__c_9232cdc2dbb8 (c : Fin n → kˣ →* ℂˣ) (hc : ∀ i, IsSmoothChar (c i)) : IsSmooth (ρc c) := by sorry

alias «UpperTheory».«TNZ».«Grp».«P_spCount».«isSmooth_ρc» := P2M_UpperTheory_TNZ_Grp_P_spCount_isSmooth__c_9232cdc2dbb8
