-- Prove2me | Theorems.hex_00.hex_7b.Thm_UpperTheory_Gal_productCup_of_system_coordinateSystem_degree_one_of_universalDerivation
-- name    : UpperTheory.Gal.productCup_of_system.coordinateSystem_degree_one_of_universalDerivation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:54:19.658763+00:00
-- url     : https://prove2.me/theorems/007b9394-fd80-5339-a6f9-7f3582d8b27e
-- title:
--   product Cup of system: coordinate System degree one of universal Derivation
-- statement:
--   The product Cup of system construction uses the coordinate System degree one of universal Derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CoordinateSystemDegreeOneOfUniversalDerivation.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CoordinateSystemDegreeOneOfUniversalDerivation.lean#L16-L58

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_c7.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CoordinateSystemDegreeOneOfUniversalDerivation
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

theorem UpperTheory.Gal.productCup_of_system.coordinateSystem_degree_one_of_universalDerivation :
    L1 → SysOk → WdUni → CechKoszulSystemBoundaryCriterion := by sorry
