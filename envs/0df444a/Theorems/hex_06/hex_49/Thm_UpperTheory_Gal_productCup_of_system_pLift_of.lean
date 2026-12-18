-- Prove2me | Theorems.hex_06.hex_49.Thm_UpperTheory_Gal_productCup_of_system_pLift_of
-- name    : UpperTheory.Gal.productCup_of_system.pLift_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:56:55.545686+00:00
-- url     : https://prove2.me/theorems/0649e6a1-9a73-5f0c-84f4-f2e9304ff3c1
-- title:
--   product Cup of system: p Lift of
-- statement:
--   The product Cup of system construction uses the p Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PPLift.lean#L342-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PPLift.lean#L342-L380

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_06.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraStandardOpenIffPowSmulStatement
import Definitions.hex_1a.hex_be.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPLift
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

theorem UpperTheory.Gal.productCup_of_system.pLift_of :
    ThMu → ThMuLat → KapInd → ActsLin → LatA → GoodZ → SysOk → WdUni → PLift := by sorry
