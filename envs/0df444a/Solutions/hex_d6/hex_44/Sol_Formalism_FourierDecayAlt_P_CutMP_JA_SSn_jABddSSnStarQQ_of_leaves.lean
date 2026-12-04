-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.jABddSSnStarQQ_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:48:55.85315+00:00
-- url     : https://prove2.me/submissions/0d405e1d-4495-47f4-a48f-3fcb527ed651

import Definitions.hex_e6.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddGen
import Definitions.hex_c2.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnAsm
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Definitions.hex_ae.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnFinal
import Theorems.hex_5e.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_sSnRealiser_of
import Theorems.hex_d0.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_jABddSSnStarQQ_of
import Theorems.hex_55.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_real_to_bounded_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution (hCh : ChainBd) (hG : SSnGeom) (hR : SSnRep) : JABddSSnStarQQ :=
  jABddSSnStarQQ_of real_to_bounded_holds (sSnRealiser_of hCh hG hR)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
