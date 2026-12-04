-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.maxpow_le_onepow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:08.21558+00:00
-- url     : https://prove2.me/submissions/2c5a5d8d-5eb4-4d05-be30-9a32d6cf0c2a

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_ea.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitTailEstimates
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.G MeasureTheory Filter
noncomputable section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution {x y a : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (ha : 0 ≤ a) :
    (1 + x) ^ (-a) ≤ (max 1 y) ^ (-a) := by
  refine Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (le_max_left _ _)) ?_ (by linarith)
  exact max_le (by linarith) (by linarith)
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
