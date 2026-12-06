-- Prove2me | solution 1 for GlobalTheory.isHerm_plane_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:17.959218+00:00
-- url     : https://prove2.me/submissions/cdc6e36e-17f4-4664-8435-7ddc8d640071

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
import Theorems.hex_1d.hex_cd.Thm_GlobalTheory_HermPlaneCompl_isHerm_compl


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ r s : ℕ),
    X.IsHerm σ B r s → H.IsAdapted σ B X X₁ j₀ j₁ → X₁.IsHerm σ B (r - 1) (s - 1) :=
  fun _ _ _ _ _ _ _ _ _ hB _ _ _ _ _ _ _ _ _ hX hH => GlobalTheory.HermPlaneCompl.isHerm_compl hB hX hH
end GlobalTheory
