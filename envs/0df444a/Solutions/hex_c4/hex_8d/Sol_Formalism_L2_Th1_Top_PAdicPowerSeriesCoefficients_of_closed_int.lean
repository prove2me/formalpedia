-- Prove2me | solution 1 for Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.of_closed_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:14:02.335683+00:00
-- url     : https://prove2.me/submissions/72867d8e-a421-4a65-bd79-de0f5de4ff82

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_72.hex_d8.Thm_Formalism_L2_Th1_D_BrC_of_closed_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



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
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
theorem _root_.solution {σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l} (hU : UnrOK (MaximalUnramifiedExtension l) l σ) {P : ℂ_[l] → Prop}
    (hc : IsClosed {z : ℂ_[l] | P z}) (hi : ∀ n : ℤ, P (n : ℂ_[l])) {x : MaximalUnramifiedExtension l} (hx : ‖x‖ ≤ 1)
    (hs : σ x = x) : P (x : ℂ_[l]) :=
  BrC.of_closed_int hU (P := fun z : MaximalUnramifiedExtension l => P (z : ℂ_[l])) (hc.preimage continuous_subtype_val)
    (fun n => by simpa using hi n) hx hs
end Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
