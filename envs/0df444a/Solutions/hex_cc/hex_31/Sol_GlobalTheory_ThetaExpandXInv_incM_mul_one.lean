-- Prove2me | solution 1 for GlobalTheory.ThetaExpandXInv.incM_mul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:02:48.881772+00:00
-- url     : https://prove2.me/submissions/64929881-8cb6-4aa3-ad6a-842b061e15e8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_52.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEquivariance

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThetaExpandXInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThetaExpandXInv
theorem _root_.solution {n n₁ d₁ : ℕ} (ι : Matrix (Fin n) (Fin n₁) E) (U : Matrix (Fin n₁) (Fin d₁) E) :
    incM F (ι * U) = incM F ι * incM F U * (incM F (1 : Matrix (Fin d₁) (Fin d₁) E))ᵀ := by
  have h1 : incM F (1 : Matrix (Fin d₁) (Fin d₁) E) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1, Matrix.transpose_one, Matrix.mul_one]
  unfold incM
  rw [Matrix.map_mul]
end GlobalTheory.ThetaExpandXInv
