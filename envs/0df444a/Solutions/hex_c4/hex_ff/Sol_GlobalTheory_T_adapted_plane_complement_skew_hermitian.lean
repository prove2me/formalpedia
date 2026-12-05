-- Prove2me | solution 1 for GlobalTheory.T.adapted_plane_complement_skew_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:21.91549+00:00
-- url     : https://prove2.me/submissions/8887a5da-f4a5-4b9a-9b46-0e8c4e2dc86a

import Mathlib
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitian
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitianStatement
import Theorems.hex_07.hex_de.Thm_GlobalTheory_plane_compl_skew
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
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∀ i j, σ (W₁.J j i) = -W₁.J i j := by
  first | exact @GlobalTheory.plane_compl_skew | exact GlobalTheory.plane_compl_skew | (intros; apply GlobalTheory.plane_compl_skew <;> assumption)
