-- Prove2me | solution 1 for Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.map_expF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:20:32.359474+00:00
-- url     : https://prove2.me/submissions/748a6976-cbe2-40e6-907a-cfadc743f78b

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_35.hex_cf.Thm_Formalism_L2_Th1_Top_PAdicPowerSeriesCoefficients_cc_map
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_72.hex_7a.Thm_P2M_Formalism_L2_Th1_B_Map_map_psubst__d587dd5fe1df
import Theorems.hex_3b.hex_a4.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_map_lgF__08bf31594570
import Theorems.hex_f0.hex_1b.Thm_P2M_Formalism_L2_Th1_E_Joints_map_lgF__e341924aea8f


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')
namespace Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) : PowerSeries.map φ (expF K l) = expF K' l := by
  refine (expSpec K' l hl).2.2.2 _ (cc_map φ (expSpec K l hl).1) ?_
  rw [← Formalism.L2.Th1.E.Joints.map_lgF' φ l, ← Formalism.L2.Th1.B.Map.map_psubst' φ (expSpec K l hl).1,
    (expSpec K l hl).2.1, PowerSeries.map_X]
end Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
