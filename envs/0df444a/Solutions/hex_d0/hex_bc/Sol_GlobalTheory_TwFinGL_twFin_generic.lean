-- Prove2me | solution 1 for GlobalTheory.TwFinGL.twFin_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:43.746162+00:00
-- url     : https://prove2.me/submissions/f22a7b8d-9a8d-4922-9b68-8fc3f8b4eac7

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_0d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigKQMemIntKQ
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariantStatement
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecompositionStatement
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecompositionStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
import Definitions.hex_ce.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpenStatement
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNorm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ad.hex_0e.Thm_GlobalTheory_T_twisted_centralizer_norm_invariant
import Theorems.hex_cd.hex_19.Thm_GlobalTheory_T_twisted_fixed_coset_decomposition
import Theorems.hex_a3.hex_e8.Thm_GlobalTheory_T_twisted_norm_fixed_decomposition
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFinGL
namespace GlobalTheory.TwFinGL
theorem _root_.solution : ∀ {H : Type} [Group H] (θ : H →* H) (K₀ : Subgroup H) (δ : H) (r : ℕ), 0 < r → (∀ h, (⇑θ)^[r] h = h) →
    (∀ k ∈ K₀, θ k ∈ K₀) → (∀ g : H, Subgroup.Commensurable (K₀.map (MulAut.conj g).toMonoidHom) K₀) →
    (∀ a ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}, ∀ b ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}, a * b = b * a) →
    (∃ G : Finset H, (∀ g ∈ G, g ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ}) ∧
      Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} ≤
        Subgroup.closure ((G : Set H) ∪ ((Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} ⊓ K₀ : Subgroup H) : Set H))) →
    GlobalTheory.TwFin.TwFin θ K₀ δ (GlobalTheory.LKMid.nrmG θ r δ) := by
  intro H _ θ K₀ δ r hr hθr hθK hcomm hZc hfg
  obtain ⟨hτZ, hτr⟩ := GlobalTheory.T.twisted_centralizer_norm_invariant θ δ r hr hθr
  obtain ⟨U, hUZ, hUK, hUτ, hUfg, hUcov⟩ :=
    GlobalTheory.T.twisted_norm_fixed_decomposition θ K₀ δ r hr hθr hθK hcomm _ hτZ hτr hfg
  intro E
  choose! F hF using hUcov
  obtain ⟨S, hS⟩ := GlobalTheory.T.twisted_fixed_coset_decomposition _ U ((MulAut.conj δ).toMonoidHom.comp θ) r hr hτZ hτr hZc hUZ hUτ hUfg
    (E.biUnion fun e => F e δ⁻¹)
  refine ⟨S, ?_⟩
  intro t htN hE
  obtain ⟨e, he, k, hk, hek⟩ := hE
  have htZ : t ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]; exact htN.symm
  have hτt : ((MulAut.conj δ).toMonoidHom.comp θ) t = δ * θ t * δ⁻¹ := rfl
  have hc : t⁻¹ * ((MulAut.conj δ).toMonoidHom.comp θ) t ∈ Subgroup.centralizer {GlobalTheory.LKMid.nrmG θ r δ} :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ htZ) (hτZ t htZ)
  have hc' : t⁻¹ * ((MulAut.conj δ).toMonoidHom.comp θ) t = e * k * δ⁻¹ := by
    rw [hτt, ← mul_assoc, ← mul_assoc, hek]
  obtain ⟨f, hf, u, hu, hfu⟩ := hF e δ⁻¹ _ hc k hk hc'
  obtain ⟨b, -, hbτ, s, hs, u', hu', hbt⟩ :=
    hS t htZ ⟨f, Finset.mem_biUnion.2 ⟨e, he, hf⟩, u, hu, hfu⟩
  refine ⟨b, ?_, s, hs, u', hUK hu', hbt⟩
  change b * δ = δ * θ b
  have h1 : δ * θ b * δ⁻¹ = b := hbτ
  calc b * δ = δ * θ b * δ⁻¹ * δ := by rw [h1]
    _ = δ * θ b := by rw [inv_mul_cancel_right]
end GlobalTheory.TwFinGL
