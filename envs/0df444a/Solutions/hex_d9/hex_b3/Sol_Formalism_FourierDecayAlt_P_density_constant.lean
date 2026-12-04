-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.density_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:03:13.406334+00:00
-- url     : https://prove2.me/submissions/cd4fff81-7fed-46b4-b31e-8f8366151318

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Definitions.hex_f3.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreIntegralCells
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Theorems.hex_04.hex_c1.Thm_Formalism_FourierDecayAlt_P_phi_zero_hermitian_curvature
import Theorems.hex_08.hex_27.Thm_Formalism_FourierDecayAlt_P_pb_densC_of
import Theorems.hex_8f.hex_93.Thm_Formalism_FourierDecayAlt_P_vector_vanishes_big_cell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.DensC :=
  pb_densC_of phi_zero_hermitian_curvature vector_vanishes_big_cell
end Formalism.FourierDecayAlt.P
