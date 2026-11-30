-- Prove2me | solution 1 for GlobalTheory.ThetaConj.ProdLin.iteratedFDeriv_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:40.566686+00:00
-- url     : https://prove2.me/submissions/54e830a0-6e82-498a-8345-31aac673783c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj GlobalTheory.ThetaConj.ProdLin
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : I → E}
  {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace GlobalTheory.ThetaConj.ProdLin
theorem _root_.solution {F : E → ℂ} (hF : ContDiff ℂ ⊤ F) (n : ℕ) (m : Fin (n + 1) → E) :
    iteratedFDeriv ℂ (n + 1) F 0 m =
      iteratedFDeriv ℂ n (fun z => fderiv ℂ F z (m (Fin.last n))) 0 (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_clm_apply_const_apply (n := ⊤) (hF.fderiv_right (m := ⊤) le_top) le_top]
end GlobalTheory.ThetaConj.ProdLin
