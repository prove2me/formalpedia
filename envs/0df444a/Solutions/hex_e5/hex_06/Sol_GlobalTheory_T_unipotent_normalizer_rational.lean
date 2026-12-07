-- Prove2me | solution 1 for GlobalTheory.T.unipotent_normalizer_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:17.184515+00:00
-- url     : https://prove2.me/submissions/d454e134-fff7-4843-a052-f808d4ef5dd6

import Mathlib
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_27.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRationalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1a.hex_3f.Thm_GlobalTheory_StabNormal_stab_normalises_unip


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → ∀ (t : (AE F E)ˣ) (m : UA σ Y.J), IsLevi (W₁ := Y₁) H t 1 m → ∀ q ∈ ratU σ Y.J ⊓ Subgroup.closure {g : UA σ Y.J | mat g *ᵥ incV F H.x = incV F H.x}, (∀ u ∈ unip σ Y H, q * u * q⁻¹ ∈ unip σ Y H) ∧ m⁻¹ * q * m * q⁻¹ ∈ unip σ Y H := by
  first | exact @GlobalTheory.StabNormal.stab_normalises_unip | exact GlobalTheory.StabNormal.stab_normalises_unip | (intros; apply GlobalTheory.StabNormal.stab_normalises_unip <;> assumption)
end _root_.GlobalTheory.T
