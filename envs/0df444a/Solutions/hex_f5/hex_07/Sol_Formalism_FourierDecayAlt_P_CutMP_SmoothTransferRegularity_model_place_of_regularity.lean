-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.model_place_of_regularity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:46.586234+00:00
-- url     : https://prove2.me/submissions/f30b3e87-382e-475f-a2e0-8e71acff3a12

import Definitions.hex_56.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSDistEigen
import Definitions.hex_0a.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGradedRegFFM
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
import Theorems.hex_77.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_transfer_smooth_of_regularity
import Theorems.hex_ea.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_3__6ba08e73cebe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution (hR : GRegJ) (h3 : ModelPlaceBuilt3) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_3' (transfer_smooth_of_regularity hR) h3
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
