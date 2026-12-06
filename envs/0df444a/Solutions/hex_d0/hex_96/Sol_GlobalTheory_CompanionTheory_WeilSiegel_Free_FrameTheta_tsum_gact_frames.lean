-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta.tsum_gact_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:23:44.217552+00:00
-- url     : https://prove2.me/submissions/4912be1f-892a-4c6a-8004-e8673076ac95

import Mathlib
import Definitions.hex_95.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableEmbeddingOfInjectiveProperStatement
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_2d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureExtensionByScalar
import Theorems.hex_be.hex_79.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_FrameTheta_linearIndependent_gact
import Theorems.hex_d1.hex_31.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_gact_inv
import Theorems.hex_b9.hex_c6.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_inv_gact
import Theorems.hex_ec.hex_4e.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gramE_gact
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory.CompanionTheory.SW.ThetaStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
theorem _root_.solution (σ : E →ₐ[F] E) {M n : ℕ} {J : Matrix (Fin M) (Fin M) E}
    (g : UJ (σ : E →+* E) J) (T : Matrix (Fin n) (Fin n) E) (f : (Fin n → Fin M → E) → ℝ≥0∞) :
    ∑' X : framesE σ J T, f (gact σ g X.1) = ∑' X : framesE σ J T, f X.1 := by
  let e : framesE σ J T ≃ framesE σ J T :=
    { toFun := fun X => ⟨gact σ g X.1, linearIndependent_gact σ g X.2.1, by
        rw [gramE_gact]; exact X.2.2⟩
      invFun := fun X => ⟨gact σ g⁻¹ X.1, linearIndependent_gact σ g⁻¹ X.2.1, by
        rw [gramE_gact]; exact X.2.2⟩
      left_inv := fun X => Subtype.ext (gact_inv_gact σ g X.1)
      right_inv := fun X => Subtype.ext (gact_gact_inv σ g X.1) }
  exact e.tsum_eq (fun X => f X.1)
end GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
