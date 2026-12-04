-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTConn_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:01:53.254626+00:00
-- url     : https://prove2.me/submissions/91068cdd-3475-4b66-84db-ed64d033a98e

import Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
import Definitions.hex_62.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnFinal
import Theorems.hex_0b.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTCPhase_of_cut
import Theorems.hex_17.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTConn_of_cut
import Theorems.hex_c4.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_transform_holds
import Theorems.hex_58.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_torus_parameter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTConnOfLeaves := fun hL hR hC hH hA =>
  gTConn_of_cut hL (gTCPhase_of_cut hR hC hH hA torus_parameter) gauge_transform_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
