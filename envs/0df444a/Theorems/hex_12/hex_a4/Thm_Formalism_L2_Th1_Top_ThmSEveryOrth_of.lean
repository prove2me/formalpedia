-- Prove2me | Theorems.hex_12.hex_a4.Thm_Formalism_L2_Th1_Top_ThmSEveryOrth_of
-- name    : Formalism.L2.Th1.Top.ThmSEveryOrth_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:59.791496+00:00
-- url     : https://prove2.me/theorems/12a4f5ea-39b7-5bdb-808f-d5d8d6f134ea
-- title:
--   Top: Thm SEvery Orth of
-- statement:
--   The Top construction uses the Thm SEvery Orth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/StructureTheoremCMOfUniformGaussModelsOfHypShape.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/StructureTheoremCMOfUniformGaussModelsOfHypShape.lean#L22-L38

import Definitions.hex_cd.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementE
import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_4e.hex_cb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_StructureTheoremCMOfUniformGaussModelsOfHypShape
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

theorem Formalism.L2.Th1.Top.ThmSEveryOrth_of (hS : OrthShape) : ThmSEveryOrth := by sorry
