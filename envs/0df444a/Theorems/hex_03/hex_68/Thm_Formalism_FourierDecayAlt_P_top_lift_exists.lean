-- Prove2me | Theorems.hex_03.hex_68.Thm_Formalism_FourierDecayAlt_P_top_lift_exists
-- name    : Formalism.FourierDecayAlt.P.top_lift_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:31:38.488514+00:00
-- url     : https://prove2.me/theorems/03682f49-2ccd-5bae-87da-1f722f992aa0
-- title:
--   P: top lift exists
-- statement:
--   The P construction uses the top lift exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLFinal.lean#L26-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLFinal.lean#L26-L142

import Definitions.hex_8c.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLChoiceChk
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_34.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IdentityOperator
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_68.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftZeroOrder
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_83.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfXOfParts
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Definitions.hex_d7.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorFrame
import Definitions.hex_5f.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
set_option maxHeartbeats 400000

theorem Formalism.FourierDecayAlt.P.top_lift_exists : Formalism.FourierDecayAlt.TL.TopLiftExists3 := by sorry
