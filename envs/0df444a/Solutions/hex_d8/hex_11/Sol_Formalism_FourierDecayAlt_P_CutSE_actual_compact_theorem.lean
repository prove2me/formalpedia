-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.actual_compact_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:48.171474+00:00
-- url     : https://prove2.me/submissions/b667e968-f9af-4120-a732-52129a0077d5

import Definitions.hex_9c.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopR
import Definitions.hex_6a.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrpFinal
import Definitions.hex_e6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpX
import Definitions.hex_61.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhR
import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhvR
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Theorems.hex_1d.hex_67.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_operator_R
import Theorems.hex_66.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_operator_R_adjoint
import Theorems.hex_6a.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutSE_thmPActualCpt_of_R


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : Formalism.FourierDecayAlt.P5.ThmPActualCpt := thmPActualCpt_of_R spectral_operator_R spectral_operator_R_adjoint
end Formalism.FourierDecayAlt.P.CutSE
