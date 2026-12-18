-- Prove2me | Theorems.hex_19.hex_67.Thm_UpperTheory_Gal_productCup_of_system_filtrationCocycleLiftCriterion_of_wdBasic
-- name    : UpperTheory.Gal.productCup_of_system.filtrationCocycleLiftCriterion_of_wdBasic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:30:00.180156+00:00
-- url     : https://prove2.me/theorems/19672b61-a9c5-521c-9e2f-9bca58bcad6e
-- title:
--   product Cup of system: filtration Cocycle Lift Criterion of wd Basic
-- statement:
--   The product Cup of system construction uses the filtration Cocycle Lift Criterion of wd Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FiltrationCocycleLiftCriterionOfWdBasic.lean#L69-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FiltrationCocycleLiftCriterionOfWdBasic.lean#L69-L150

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_33.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationCocycleLiftCriterionOfWdBasic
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

theorem UpperTheory.Gal.productCup_of_system.filtrationCocycleLiftCriterion_of_wdBasic :
    WdBasic → FiltrationCocycleLiftCriterion := by sorry
