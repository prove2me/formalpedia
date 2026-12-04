-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSS_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:12.295487+00:00
-- url     : https://prove2.me/submissions/5479d1bf-6f85-44c1-b5e7-bbe0908e7fd9

import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_12.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhase
import Definitions.hex_79.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadT
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Definitions.hex_3f.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTSS
import Theorems.hex_10.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSS_of_adj_radT
import Theorems.hex_37.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_torus_local_holds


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
theorem _root_.solution : GTSSAdjPt → GTSS := fun hA => gTSS_of_adj_radT hA radial_torus_local_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
