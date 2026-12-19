-- Prove2me | Theorems.hex_14.hex_ef.Thm_UpperTheory_Gal_InertialTypesAlt_cuspIne
-- name    : UpperTheory.Gal.InertialTypesAlt.cuspIne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:56:58.250466+00:00
-- url     : https://prove2.me/theorems/14ef6bc2-d667-5fc7-91ea-0bfe32772d99
-- title:
--   Inertial Types Alt: cusp Ine
-- statement:
--   The Inertial Types Alt construction uses the cusp Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PCuspIne.lean#L14-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PCuspIne.lean#L14-L57

import Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
import Definitions.hex_17.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_ExtEx
import Definitions.hex_a0.hex_77.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
import Definitions.hex_2f.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeIff
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeEx
import Definitions.hex_69.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PCuspIne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC UpperTheory.Gal.InertialTypesAlt
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 800000

theorem UpperTheory.Gal.InertialTypesAlt.cuspIne :
    TameRead → TypeChar → NameOf → BaseQ → CuspIne := by sorry
