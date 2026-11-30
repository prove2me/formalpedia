-- Prove2me | Theorems.hex_1a.hex_98.Thm_Formalism_L2_Th1_Top_gaussFormCM_of_uniformGaussModels_of_hypShape
-- name    : Formalism.L2.Th1.Top.gaussFormCM_of_uniformGaussModels_of_hypShape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:59.945366+00:00
-- url     : https://prove2.me/theorems/1a987323-61ed-548f-8de4-f18ad001239c
-- title:
--   Top: gauss Form CM of uniform Gauss Models of hyp Shape
-- statement:
--   The Top construction uses the gauss Form CM of uniform Gauss Models of hyp Shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/GaussFormCMOfUniformGaussModelsOfHypShape.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/GaussFormCMOfUniformGaussModelsOfHypShape.lean#L24-L35

import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_c7.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_GaussFormCMOfUniformGaussModelsOfHypShape
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (cm4)

theorem Formalism.L2.Th1.Top.gaussFormCM_of_uniformGaussModels_of_hypShape (hK : uniformGaussModelConditionReformulated) (hS : HypShape) : GaussFormCM := by sorry
