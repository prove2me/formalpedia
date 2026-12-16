-- Prove2me | solution 1 for GlobalTheory.ThKExpandY.form_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:19.470489+00:00
-- url     : https://prove2.me/submissions/cdaa77ee-d7a5-483d-9579-4e507fe0aacb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_b8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairDecompositionStatement
import Definitions.hex_29.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneIntertwiningIntegralStatement
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneLocalFunctionalIdentityStatement
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDimension
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKExpandY
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKExpandY
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : E) (a y : Fin n → E) :
    form σ J (c • a) y = c * form σ J a y := by
  unfold form; rw [smul_dotProduct, smul_eq_mul]
end GlobalTheory.ThKExpandY
