-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.Top.gcUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:36.126212+00:00
-- url     : https://prove2.me/submissions/42133e7f-f39b-4f29-b1b4-1561c71d2e0d

import Definitions.hex_ef.hex_73.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KOneConsequence
import Definitions.hex_0d.hex_cb.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_OmegaOfTraceDuality
import Definitions.hex_56.hex_d8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_FrobeniusPartialCoboundaryBound
import Definitions.hex_bd.hex_e2.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_ExpansionsAtPlaces
import Definitions.hex_24.hex_f9.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGauss
import Definitions.hex_bc.hex_8e.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EKernel
import Definitions.hex_31.hex_69.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EChain
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Theorems.hex_0c.hex_12.Thm_Formalism_InvariantFactorPaths_G7_g_c_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7 Formalism.InvariantFactorPaths.G7.Top
open Formalism.InvariantFactorPaths.G7
namespace Formalism.InvariantFactorPaths.G7.Top
theorem _root_.solution : GcUnique := g_c_unique
end Formalism.InvariantFactorPaths.G7.Top
