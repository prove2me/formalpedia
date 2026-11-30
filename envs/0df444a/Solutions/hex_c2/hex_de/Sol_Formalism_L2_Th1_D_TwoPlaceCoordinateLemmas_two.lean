-- Prove2me | solution 1 for Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas.two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:24.675397+00:00
-- url     : https://prove2.me/submissions/dc1d354a-5181-4530-b968-1ae78dcffcac

import Definitions.hex_2d.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TwoPlaces
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_5f.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionRelationOfExpSpec
import Definitions.hex_b2.hex_ff.Def_Formalism_GaussJetBounds_StatementW
import Definitions.hex_e7.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TwoPlaces
import Theorems.hex_19.hex_6c.Thm_Formalism_L2_Th1_D_TwoPlaceCoordinateLemmas_twoPlaces
import Theorems.hex_56.hex_4d.Thm_Formalism_L2_Th1_D_biextension_relation_holds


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog bSum idM ZV serAlong HasJetBound OrbitsMul opAlong jetPairPoly)
open Formalism.InvariantFactorPaths.G7 (Simeq UnrOK IsLawOfLog)
open MvPowerSeries
open Formalism.L2.Th1.D Formalism.L2.Th1.D.BiextensionAlongSeries
namespace Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
theorem _root_.solution : TwoPlaces := twoPlaces biextension_relation_holds
end Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
