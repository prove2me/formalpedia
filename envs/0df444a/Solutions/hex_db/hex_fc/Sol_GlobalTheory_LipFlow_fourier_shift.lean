-- Prove2me | solution 1 for GlobalTheory.LipFlow.fourier_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:24:01.14161+00:00
-- url     : https://prove2.me/submissions/ae88c4cd-fea3-4433-8fd5-49cb47e9ef5b

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_18.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOfExpDecayOfFourierEqZeroOnHalfLine
import Definitions.hex_93.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralNonnegOfSums
import Definitions.hex_51.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CauchySchwarz
import Definitions.hex_b1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.LipFlow
namespace GlobalTheory.LipFlow
theorem _root_.solution (φ : ℝ → ℂ) (ξ r : ℝ) :
    ∫ s : ℝ, Complex.exp (-(Complex.I * ξ * s)) * φ (r + s)
      = Complex.exp (Complex.I * ξ * r) * ∫ s : ℝ, Complex.exp (-(Complex.I * ξ * s)) * φ s := by
  rw [← integral_const_mul,
    ← integral_add_left_eq_self (fun s : ℝ => Complex.exp (Complex.I * ξ * r) *
      (Complex.exp (-(Complex.I * ξ * s)) * φ s)) r]
  congr 1; funext s
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
end GlobalTheory.LipFlow
