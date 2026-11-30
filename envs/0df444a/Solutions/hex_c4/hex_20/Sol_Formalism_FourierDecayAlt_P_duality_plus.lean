-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.duality_plus
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:14:04.119599+00:00
-- url     : https://prove2.me/submissions/9fb1357e-0da2-4821-b274-c65446116b54

import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_96.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondEmbedMulFirstEmbedApply
import Definitions.hex_18.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteOfEntries
import Theorems.hex_d3.hex_e9.Thm_Formalism_FourierDecayAlt_P_Wd9_dualPlus_of
import Theorems.hex_1a.hex_e4.Thm_Formalism_FourierDecayAlt_P_exchange_relation_minus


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
theorem _root_.solution : Formalism.FourierDecayAlt.Wd.DualPlus := Wd9.dualPlus_of exchange_relation_minus
end Formalism.FourierDecayAlt.P
