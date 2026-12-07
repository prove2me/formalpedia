-- Prove2me | solution 1 for GlobalTheory.T.local_factor_character_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:54.578575+00:00
-- url     : https://prove2.me/submissions/aa77dcf5-8780-4250-a64c-9d28c89ab4a5

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentity
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1c.hex_c5.Thm_GlobalTheory_ConeLawAChar_fac_div_conj
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ t : (AE F E)ˣ, GlobalTheory.ThK.LemF.fac X.β (((b + 2 : ℕ) : ℝ) / 2) t *
      ((X.ν (Units.map (cA σ : AE F E →* AE F E) t) : ℂ) *
        ((absE F E (Units.map (cA σ : AE F E →* AE F E) t) : ℝ) : ℂ) ^ ((b + 2 - a') / 2))⁻¹ =
      GlobalTheory.ThK.LemF.fac X.α ((a' : ℝ) / 2) t := by
  first | exact @GlobalTheory.ConeLawAChar.fac_div_conj | exact GlobalTheory.ConeLawAChar.fac_div_conj | (intros; apply GlobalTheory.ConeLawAChar.fac_div_conj <;> assumption)
end _root_.GlobalTheory.T
