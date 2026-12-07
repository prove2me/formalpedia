-- Prove2me | Theorems.hex_37.hex_bc.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_cptPart_map_equiv__c354d1a14248
-- name    : P2M_GlobalTheory_BCT_SplitCtMatch_cptPart_map_equiv__c354d1a14248
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:36.761036+00:00
-- url     : https://prove2.me/theorems/37bc4c8b-e440-590f-a0d1-31af1f1f92ff
-- title:
--   P2 M Global Theory BCT Split Ct Match cpt Part map equiv  c354d1a14248: P2 M Global Theory BCT Split Ct Match cpt Part map equiv  c354d1a14248
-- statement:
--   The P2 M Global Theory BCT Split Ct Match cpt Part map equiv  c354d1a14248 construction uses the P2 M Global Theory BCT Split Ct Match cpt Part map equiv  c354d1a14248 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L103-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L103-L121

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch
open GlobalTheory.TwOrbConj
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem P2M_GlobalTheory_BCT_SplitCtMatch_cptPart_map_equiv__c354d1a14248 (e : G ≃ₜ* H) (T : Subgroup G) :
    cptPart (T.map (e : G →* H)) = (cptPart T).map (e : G →* H) := by sorry

alias «GlobalTheory».«BCT».«SplitCtMatch».«cptPart_map_equiv'» := P2M_GlobalTheory_BCT_SplitCtMatch_cptPart_map_equiv__c354d1a14248
