-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.regularity_bundle_from_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:21.521522+00:00
-- url     : https://prove2.me/submissions/34ddc313-b54c-4171-8339-b47d1ae95416

import Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
import Definitions.hex_5d.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityBundleFromHypotheses
import Theorems.hex_72.hex_ee.Thm_Formalism_FourierDecayAlt_P_S3dx4_quadConv_of
import Theorems.hex_b7.hex_e6.Thm_Formalism_FourierDecayAlt_P_S3dx4_ooConv_of
import Theorems.hex_ce.hex_2e.Thm_Formalism_FourierDecayAlt_P_S3dx4_phiReg_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.ThreeDimData.More.MoreOfSteps :=
  fun hSch hNIs hNI hGS hGG hDD hBC _ =>
    ⟨Formalism.FourierDecayAlt.P.S3dx4.phiReg_of hSch hNIs hGG hDD hBC, Formalism.FourierDecayAlt.P.S3dx4.ooConv_of hSch hNIs hNI hGG hDD hBC,
      Formalism.FourierDecayAlt.P.S3dx4.quadConv_of hSch hNIs hNI hGS hGG hDD hBC⟩
end Formalism.FourierDecayAlt.P
