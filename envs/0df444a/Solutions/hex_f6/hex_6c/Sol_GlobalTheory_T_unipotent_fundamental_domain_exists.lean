-- Prove2me | solution 1 for GlobalTheory.T.unipotent_fundamental_domain_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:31.826498+00:00
-- url     : https://prove2.me/submissions/790ec089-6772-42b3-a77e-b634d1000edd

import Mathlib
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_UnipMassHerm_exists_fundDom_unip_herm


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
    ∀ μN : Measure (unip σ G.V H), μN.IsHaarMeasure →
    ∃ 𝓕 : Set (unip σ G.V H), IsFundamentalDomain ((ratU σ G.V.J).subgroupOf (unip σ G.V H)) 𝓕 μN ∧ μN 𝓕 ≠ 0 ∧ μN 𝓕 ≠ ⊤ := by
  first | exact @GlobalTheory.UnipMassHerm.exists_fundDom_unip_herm | exact GlobalTheory.UnipMassHerm.exists_fundDom_unip_herm | (intros; apply GlobalTheory.UnipMassHerm.exists_fundDom_unip_herm <;> assumption)
end _root_.GlobalTheory.T
