-- Prove2me | solution 1 for GlobalTheory.T.levi_map_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:24:23.374064+00:00
-- url     : https://prove2.me/submissions/b7c5f4fa-a747-40ba-9ec2-7a7c29c31e53

import Mathlib
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapContinuous
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fd.hex_35.Thm_GlobalTheory_LeviSectionCont_continuous_levi_section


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
    ∀ m : (AE F E)ˣ → UA σ G₁.V.J → UA σ G.V.J, (∀ l g₀, IsLevi H l g₀ (m l g₀)) →
    Continuous (fun p : (AE F E)ˣ × UA σ G₁.V.J => m p.1 p.2) := by
  first | exact @GlobalTheory.LeviSectionCont.continuous_levi_section | exact GlobalTheory.LeviSectionCont.continuous_levi_section | (intros; apply GlobalTheory.LeviSectionCont.continuous_levi_section <;> assumption)
end _root_.GlobalTheory.T
