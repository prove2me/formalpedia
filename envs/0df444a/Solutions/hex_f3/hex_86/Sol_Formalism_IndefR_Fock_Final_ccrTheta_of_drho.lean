-- Prove2me | solution 1 for Formalism.IndefR.Fock.Final.ccrTheta_of_drho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:17:56.421988+00:00
-- url     : https://prove2.me/submissions/e207d7eb-d10f-456d-bc91-888787340486

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Theorems.hex_32.hex_fc.Thm_Formalism_IndefR_Fock_Alg_unitBracket
import Theorems.hex_71.hex_e0.Thm_Formalism_IndefR_Fock_CCR_ccrTheta_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Fock.Sk
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Final
namespace Formalism.IndefR.Fock.Final
theorem _root_.solution {D : D7} (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) : CCRTheta D :=
  Formalism.IndefR.Fock.CCR.ccrTheta_of Formalism.IndefR.Fock.Alg.unitBracket hT hL hC
end Formalism.IndefR.Fock.Final
