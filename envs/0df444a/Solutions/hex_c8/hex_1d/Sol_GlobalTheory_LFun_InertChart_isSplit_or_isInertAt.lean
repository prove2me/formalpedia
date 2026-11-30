-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.isSplit_or_isInertAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:43.971923+00:00
-- url     : https://prove2.me/submissions/8cca2a9d-893d-47ef-8a89-d459a871dedb

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution (hv : IsUnram (E := E) v) : IsSplit (E := E) v ∨ ∃ w, IsInertAt F E v w := by
  classical
  refine (em _).imp_right fun hs => ?_
  set I := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal with hI
  have hI0 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  have := v.isMaximal
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hle : I ≤ Q := Ideal.map_le_iff_le_comap.2 hQv.over.le
  let P : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ.isPrime, fun h0 => hI0 (le_bot_iff.1 (h0 ▸ hle))⟩
  have h1 := hv P hQv.over.symm
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal Q v.ne_bot] at h1
  have h2 : ¬ I ≤ Q ^ 2 := fun h => (Ideal.ramificationIdx'_ne_one_iff hle).2 h h1
  have hfac : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors I, p = Q := by
    intro p hp
    obtain ⟨hpp, hpl⟩ := (Ideal.mem_normalizedFactors_iff hI0).1 hp
    by_contra hne
    exact hs ⟨⟨p, hpp, fun h0 => hI0 (le_bot_iff.1 (h0 ▸ hpl))⟩, P, fun e => hne (congrArg (·.asIdeal) e),
      (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hpp.ne_top) (Ideal.map_le_iff_le_comap.1 hpl)).symm,
      hQv.over.symm⟩
  obtain ⟨n, hn⟩ : ∃ n, I = Q ^ n := by
    refine ⟨Multiset.card (UniqueFactorizationMonoid.normalizedFactors I), ?_⟩
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [Multiset.eq_replicate_card.2 hfac, Multiset.prod_replicate, Multiset.card_replicate]
  refine ⟨P, ?_⟩
  rcases n with _ | _ | n
  · rw [hn, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact absurd hle hQ.ne_top
  · exact hn.trans (pow_one _)
  · exact absurd (hn ▸ Ideal.pow_le_pow_right (by omega)) h2
end GlobalTheory.LFun.InertChart
