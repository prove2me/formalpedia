-- Prove2me | Theorems.hex_1e.hex_91.Thm_UpperTheory_V_Pr_finPtOf
-- name    : UpperTheory.V.Pr.finPtOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:54:27.754414+00:00
-- url     : https://prove2.me/theorems/1e91af51-16c1-5d17-b44a-897f78115827
-- title:
--   Pr: fin Pt Of
-- statement:
--   The Pr construction uses the fin Pt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FinPtOf.lean#L183-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FinPtOf.lean#L183-L342

import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_7d.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_OneUnitTF
import Definitions.hex_42.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PointLoc
import Definitions.hex_21.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyFlag
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_f0.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinPtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
open UpperTheory UpperTheory.V UpperTheory.V.Pr

theorem UpperTheory.V.Pr.finPtOf : FinPtOf := by sorry
