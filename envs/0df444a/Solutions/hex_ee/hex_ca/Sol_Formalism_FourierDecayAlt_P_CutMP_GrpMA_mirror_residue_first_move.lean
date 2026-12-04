-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.GrpMA.mirror_residue_first_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:43:14.375024+00:00
-- url     : https://prove2.me/submissions/ab7535d7-2927-4e6d-ad51-6a7fc8a5bd99

import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Definitions.hex_a8.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JDRvStepAOfLvlA
import Definitions.hex_aa.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepAPf
import Theorems.hex_c4.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_lvlA_last
import Theorems.hex_88.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_jDRvStepA_of_lvlA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.GrpMA
namespace Formalism.FourierDecayAlt.P.CutMP.GrpMA
theorem _root_.solution : JDRvStepA := jDRvStepA_of_lvlA lvlA_last
end Formalism.FourierDecayAlt.P.CutMP.GrpMA
