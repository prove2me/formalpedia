-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.integral_four_of_parts_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:18:53.055663+00:00
-- url     : https://prove2.me/submissions/112db9c4-61cd-47b6-99b0-ccb7c005f376

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_a3.hex_0e.Thm_Formalism_FourierDecayAlt_P_TBBx5_formNonneg_of
import Theorems.hex_99.hex_f3.Thm_Formalism_FourierDecayAlt_P_TBBx5_integral_four_at_place_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution : IntegralFourFromComponents := by
  intro hA hSS hDL hFP Wp Wq _ _ _ _ _ _ P p nn F Y Λ K N hF hnn hgrid
  exact integral_four_at_place_of_parts hA hSS hDL p nn F Y Λ K N (formNonneg_of hA hFP p) hF hnn hgrid
end Formalism.FourierDecayAlt.P.TBBx5
