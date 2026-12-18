-- Prove2me | solution 1 for GlobalTheory.T.triple_smaller_geometry_theta_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:18:41.170121+00:00
-- url     : https://prove2.me/submissions/478a0ee1-01f2-44b4-ac3b-4ad50a2d729c

import Mathlib
import Definitions.hex_2d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryThetaCompat
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f9.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryThetaCompatStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9f.hex_69.Thm_GlobalTheory_EvFactor_evalA_factor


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W) (e₂ : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F n₁ (a + b)), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂ → ∀ ea : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F a (a + b), IsEv B G.M G₁.M 1 H'.ι (iso0 a H') ea → ∃ (eb : Fn F a (a + b) →ₗ[ℂ] Fn F n₁ (a + b)) (c : ℂ), IsEv B G₁.M M₂ H₀.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H₀.x) z} eb ∧ ∀ Ψ ∈ schA F (Fin a × Fin (a + (b + 2))), e₂ Ψ = c • eb (ea Ψ) := by
  first | exact @GlobalTheory.EvFactor.evalA_factor | exact GlobalTheory.EvFactor.evalA_factor | (intros; apply GlobalTheory.EvFactor.evalA_factor <;> assumption)
end _root_.GlobalTheory.T
