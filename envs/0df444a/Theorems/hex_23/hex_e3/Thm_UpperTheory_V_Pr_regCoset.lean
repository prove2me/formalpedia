-- Prove2me | Theorems.hex_23.hex_e3.Thm_UpperTheory_V_Pr_regCoset
-- name    : UpperTheory.V.Pr.regCoset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:31.746308+00:00
-- url     : https://prove2.me/theorems/23e3ad9e-bf99-5989-8987-02f650fcf17b
-- title:
--   Pr: reg Coset
-- statement:
--   The Pr construction uses the reg Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RegCoset.lean#L143-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RegCoset.lean#L143-L161

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_25.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FullEx
import Definitions.hex_81.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SepOfMinors
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExpSums
import Definitions.hex_d8.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalizationExistence
import Definitions.hex_f0.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StronglyIrreducible
import Definitions.hex_74.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RegCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Matrix Polynomial

theorem UpperTheory.V.Pr.regCoset :
    UpperTheory.V.Pr.RegCoset := by sorry
