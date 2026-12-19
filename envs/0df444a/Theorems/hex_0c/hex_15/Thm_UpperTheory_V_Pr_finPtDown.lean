-- Prove2me | Theorems.hex_0c.hex_15.Thm_UpperTheory_V_Pr_finPtDown
-- name    : UpperTheory.V.Pr.finPtDown
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:12:07.814603+00:00
-- url     : https://prove2.me/theorems/0c159c40-65d6-5709-a164-1b0743dd98d5
-- title:
--   Pr: fin Pt Down
-- statement:
--   The Pr construction uses the fin Pt Down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FinPtDown.lean#L113-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FinPtDown.lean#L113-L155

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_68.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CompleteDVRExt
import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CurveDVRPrecompleteFinite
import Definitions.hex_8b.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinPtDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open IsLocalRing UpperTheory.V.Fr

theorem UpperTheory.V.Pr.finPtDown :
    UpperTheory.V.Pr.FinPtDown := by sorry
