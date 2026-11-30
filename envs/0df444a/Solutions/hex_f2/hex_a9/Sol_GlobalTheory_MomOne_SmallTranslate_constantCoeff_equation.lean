-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.constantCoeff_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:31.238816+00:00
-- url     : https://prove2.me/submissions/697f0d76-050e-4e36-b5dc-dbd87337a7b8

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution (W : WeierstrassCurve ℂ_[q]) {U V : ℂ_[q]⟦X⟧}
    (h : V = MvPolynomial.aeval ![U, V] (Peq W)) :
    constantCoeff V = constantCoeff U ^ 3 + W.a₁ * constantCoeff U * constantCoeff V +
      W.a₂ * constantCoeff U ^ 2 * constantCoeff V + W.a₃ * constantCoeff V ^ 2 +
      W.a₄ * constantCoeff U * constantCoeff V ^ 2 + W.a₆ * constantCoeff V ^ 3 := by
  have hC : ∀ a : ℂ_[q], algebraMap ℂ_[q] ℂ_[q]⟦X⟧ a = C a := fun _ => rfl
  have := congrArg constantCoeff h
  simpa [Peq, hC] using this
end GlobalTheory.MomOne.SmallTranslate
