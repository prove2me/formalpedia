-- Prove2me | solution 1 for GlobalTheory.T.levi_lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:28:11.440007+00:00
-- url     : https://prove2.me/submissions/8c902040-abd3-44ac-8eb9-67c7b73edf63

import Mathlib
import Definitions.hex_13.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjective
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjectiveStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_LeviUnique_levi_unique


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (t : (AE F E)ˣ) (h₁ : UA σ G₁.V.J) (h h' : UA σ G.V.J), IsLevi H t h₁ h → IsLevi H t h₁ h' → h = h' := by
  first | exact @GlobalTheory.LeviUnique.levi_unique | exact GlobalTheory.LeviUnique.levi_unique | (intros; apply GlobalTheory.LeviUnique.levi_unique <;> assumption)
end _root_.GlobalTheory.T
