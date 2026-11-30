-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.scale_thresholds_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:50:40.962845+00:00
-- url     : https://prove2.me/submissions/595bcd51-8224-4d49-b3f9-680c7c2bde4b

import Definitions.hex_03.hex_ff.Def_Formalism_HermitianCurvature_LowerBlockNormalisedBoundFromComponents
import Definitions.hex_5e.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScaleThresholdCharacters
import Theorems.hex_b8.hex_95.Thm_Formalism_FourierDecayAlt_P_ScaleThresholdCharacters_scaleThresholds_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.PairingProductCorollary.ScaleThresholds := Formalism.FourierDecayAlt.P.ScaleThresholdCharacters.scaleThresholds_ok
end Formalism.FourierDecayAlt.P
