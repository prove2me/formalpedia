-- Prove2me | solution 1 for Formalism.L2.Th1.G.CurveRamified_of_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:17.725183+00:00
-- url     : https://prove2.me/submissions/fd360f0a-7f92-4344-b4a7-115ee1fe2ab4

import Definitions.hex_27.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementR
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Theorems.hex_7a.hex_4f.Thm_Formalism_L2_Th1_G_curve_neg_norm_holds
import Theorems.hex_57.hex_1a.Thm_Formalism_L2_Th1_G_curve_formal_first_level_holds
import Theorems.hex_bd.hex_08.Thm_Formalism_L2_Th1_G_CurveRamified_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS xPlus)
open Formalism.G (unitBall)
open WeierstrassCurveSeries
namespace Formalism.L2.Th1.G
theorem _root_.solution (hR : RamifiedShape) (hA : AdjUnitNorm) (hI : InvEndInt) :
    CurveRamified := CurveRamified_of hR hA hI curve_neg_norm_holds curve_formal_first_level_holds
end Formalism.L2.Th1.G
