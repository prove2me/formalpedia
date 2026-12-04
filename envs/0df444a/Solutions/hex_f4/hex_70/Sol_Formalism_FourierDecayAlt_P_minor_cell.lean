-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.minor_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:17:24.805394+00:00
-- url     : https://prove2.me/submissions/81d172d4-a91b-4efc-ac0c-61a6b6fb298a

import Definitions.hex_b8.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfPartsAlt
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Definitions.hex_75.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbTopFirstOf
import Definitions.hex_3b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbDegTopOfPolyTop
import Theorems.hex_10.hex_6e.Thm_Formalism_FourierDecayAlt_P_gauge_positivity
import Theorems.hex_43.hex_1e.Thm_Formalism_FourierDecayAlt_P_left_rule_cell
import Theorems.hex_04.hex_c6.Thm_Formalism_FourierDecayAlt_P_minor_cell_of_parts
import Theorems.hex_1a.hex_0e.Thm_Formalism_FourierDecayAlt_P_right_rule_derivative
import Theorems.hex_63.hex_90.Thm_Formalism_FourierDecayAlt_P_torus_cell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBN.MinorCell :=
  minor_cell_of_parts right_rule_derivative left_rule_cell torus_cell gauge_positivity
end Formalism.FourierDecayAlt.P
