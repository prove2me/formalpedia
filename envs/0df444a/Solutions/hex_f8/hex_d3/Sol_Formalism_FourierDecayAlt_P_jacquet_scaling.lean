-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.jacquet_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:14.723389+00:00
-- url     : https://prove2.me/submissions/bb281ae2-f6aa-410a-a260-5ddbc8cd1432

import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_12.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfHaar
import Theorems.hex_de.hex_32.Thm_Formalism_FourierDecayAlt_P_PTieJ_jfScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PTie.JFScale := PTieJ.jfScale
end Formalism.FourierDecayAlt.P
