-- Prove2me | Theorems.hex_2d.hex_c5.Thm_UpperTheory_Gal_productCup_of_system_idVal_of
-- name    : UpperTheory.Gal.productCup_of_system.idVal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:06:33.006738+00:00
-- url     : https://prove2.me/theorems/2dc5fdfe-6e78-5712-bb5a-c563cfab1433
-- title:
--   product Cup of system: id Val of
-- statement:
--   The product Cup of system construction uses the id Val of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PIdVal.lean#L79-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PIdVal.lean#L79-L196

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaurentConstantTermFormFunctionFieldStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_e0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleStandardOpensIffStatement
import Definitions.hex_ae.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PIdVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.idVal_of :
    LocForms → DtBasic → CRT → TrVal → ResVal → LatA → ValBasic → OmLoc → IdVal := by sorry
