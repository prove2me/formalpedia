-- Prove2me | Theorems.hex_28.hex_f0.Thm_Formalism_FourierDecayAlt_P_head_types_of_types_at
-- name    : Formalism.FourierDecayAlt.P.head_types_of_types_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:06:43.995257+00:00
-- url     : https://prove2.me/theorems/28f04212-5d63-44a9-abb6-8f52a2747fd0
-- title:
--   P: head types of types at
-- statement:
--   The P construction uses the head types of types at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentLevelZeroEqOne.lean#L119-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentLevelZeroEqOne.lean#L119-L205

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped Matrix

theorem Formalism.FourierDecayAlt.P.head_types_of_types_at : PBI.HeadTypesAt → PBI.HeadTypes := by sorry
