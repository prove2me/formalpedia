-- Prove2me | Theorems.hex_39.hex_02.Thm_Formalism_FourierDecayAlt_P_radial_raising_top
-- name    : Formalism.FourierDecayAlt.P.radial_raising_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:29.019408+00:00
-- url     : https://prove2.me/theorems/39027d24-968c-5138-b18b-724571aec2c4
-- title:
--   P: radial raising top
-- statement:
--   The P construction uses the radial raising top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbDegTopOfPolyTop.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbDegTopOfPolyTop.lean#L14-L15

import Definitions.hex_b8.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfPartsAlt
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Definitions.hex_75.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbTopFirstOf
import Definitions.hex_3b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbDegTopOfPolyTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.radial_raising_top : PBN.RadAATop := by sorry
