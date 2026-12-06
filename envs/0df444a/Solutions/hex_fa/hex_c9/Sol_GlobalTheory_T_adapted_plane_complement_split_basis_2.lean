-- Prove2me | solution 2 for GlobalTheory.T.adapted_plane_complement_split_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:24.838048+00:00
-- url     : https://prove2.me/submissions/23bc9945-4bbc-4036-9423-35140d83c37c

import Mathlib
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_03.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasisStatement
import Theorems.hex_c6.hex_27.Thm_GlobalTheory_AdaptedPlaneBasis_isSplitBasis_of_isAdapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∀ v : B.P, GlobalTheory.AdelicU.IsSplitBasis (B.τ v) W₁.L (W₁.bas v) := by
  first | exact @GlobalTheory.AdaptedPlaneBasis.isSplitBasis_of_isAdapted | exact GlobalTheory.AdaptedPlaneBasis.isSplitBasis_of_isAdapted | (intros; apply GlobalTheory.AdaptedPlaneBasis.isSplitBasis_of_isAdapted <;> assumption)
end _root_.GlobalTheory.T
