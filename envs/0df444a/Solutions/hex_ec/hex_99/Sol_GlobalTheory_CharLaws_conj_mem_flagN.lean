-- Prove2me | solution 1 for GlobalTheory.CharLaws.conj_mem_flagN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:58:33.890018+00:00
-- url     : https://prove2.me/submissions/053ef082-bf2c-48e2-bfe7-655a92b35464

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Theorems.hex_8d.hex_92.Thm_GlobalTheory_CharLaws_embedded_anisotropic_inv_fixes_isotropic
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_7c.hex_01.Thm_GlobalTheory_BesselChar_perp_fixed
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CharLaws
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.CharLaws
theorem _root_.solution (k : GA D S₀) {n : GA D S} (hn : n ∈ flagN d) :
    d.emb0 k * n * (d.emb0 k)⁻¹ ∈ flagN d := by
  have hi := (isIsoSub_e d).1
  change n ∈ NFlag S d.e at hn
  change _ ∈ NFlag S d.e
  rw [GlobalTheory.BesselChar.mem_NFlag_iff S d.e hi] at hn ⊢
  have he : mt S (d.emb0 k) ⬝ d.e.map (incA D) = d.e.map (incA D) := d.wittDecomp_anisotropicEmbedding_inclX k
  have he' : mt S (d.emb0 k)⁻¹ ⬝ d.e.map (incA D) = d.e.map (incA D) := embedded_anisotropic_inv_fixes_isotropic d k
  rw [mt_mul, mt_mul]
  exact hn.conj he he' (mt_mul_inv S _) (GlobalTheory.BesselChar.perp_fixed d.e _ he')
end GlobalTheory.CharLaws
