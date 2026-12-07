-- Prove2me | solution 1 for GlobalTheory.DblIwasawa.isCompact_and_iwasawaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:26.083393+00:00
-- url     : https://prove2.me/submissions/082a9ebd-2baf-4c5a-ba42-a4aa107616a5

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlace
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_25.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantFrameCommutesCartan
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCommutesMajorantStatement
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_41.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlace
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Theorems.hex_08.hex_72.Thm_GlobalTheory_DblIwasawa_transpose_dblGram
import Theorems.hex_c6.hex_bf.Thm_GlobalTheory_DblIwasawa_hasIwasawa_fin
import Theorems.hex_3d.hex_d7.Thm_GlobalTheory_DblIwasawa_arch
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_d4.hex_65.Thm_GlobalTheory_Core_Rk_IwArch_hasIwasawa_KArch
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_47.hex_0b.Thm_GlobalTheory_Doubling_HasIwasawa_adelic
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_Doubling_iwasawaOf_of_isCompact
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd
import Theorems.hex_49.hex_0a.Thm_GlobalTheory_Doubling_t2Space_tensorProduct_finiteExtension
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3f.hex_2b.Thm_GlobalTheory_KBridge_ofGAd_mem_stabK
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_89.hex_6a.Thm_GlobalTheory_T_stabilizer_commutes_majorant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblIwasawa
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DblIwasawa
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ (B : Base F E) (n : ℕ) (X : Spc F E n),
    IsHermND σ X.J → X.L.IsLattice E → (∀ y, y ∈ X.L ↔ ∀ x ∈ X.L, IsIntegral ℤ (form σ X.J y x)) →
    (∀ w, IsCartan (X.J.map (B.emb w).1) (X.θ w)) → ∀ X₂ : Spc F E (n + n), X₂.J = dblGram finSumFinEquiv X.J →
    X₂.L = sumLat finSumFinEquiv X.L X.L → (∀ w, X₂.θ w = blkMat finSumFinEquiv (X.θ w) (-X.θ w)) →
    ∀ K : Subgroup (UA σ X₂.J), IsStab B K → IsCompact (K : Set (UA σ X₂.J)) ∧
      IwasawaOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K := by
  intro F E _ _ _ _ _ σ hcm hun B n X hX hL hd hθ X₂ hJ₂ hL₂ hθ₂ K hK
  haveI : Submodule.IsLattice E X.L := hL
  have hQ : X₂.Jᵀ = dblGram finSumFinEquiv X.Jᵀ := by rw [hJ₂, transpose_dblGram]
  obtain ⟨a, hmaj, harch⟩ := arch hcm B X.J X.θ hX.1 hθ hQ
  have hI : HasIwasawa σ X₂.Jᵀ (KAd σ X₂.Jᵀ X.L a) := by
    refine HasIwasawa.adelic (fun v => hasIwasawa_fin hcm hun X hX hL hd hQ v) (fun w => ?_)
    obtain ⟨ε, hε⟩ := hmaj w
    exact GlobalTheory.Core.Rk.IwArch.hasIwasawa_KArch hcm hQ w _ ε hε
  have hL₂' : X₂.L.IsLattice E := by rw [hL₂]; infer_instance
  have key : ∀ g : GAd σ X₂.Jᵀ, GlobalTheory.IwLine.ofGAd σ X₂.J g ∈ K ↔ g ∈ KAd σ X₂.Jᵀ X.L a := by
    intro g
    rw [(hK _).trans (GlobalTheory.StabHaar.isStab_stabK (σ := σ) B X₂ _).symm, mem_KAd]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := GlobalTheory.T.stabilizer_commutes_majorant F E σ B (n + n) X₂ hL₂' g h
      refine ⟨fun v => ?_, fun w => ?_⟩
      · have := h2 v; rwa [hL₂] at this
      · rw [harch w, ← hθ₂ w]; exact h1 w
    · rintro ⟨h2, h1⟩
      refine GlobalTheory.KBridge.ofGAd_mem_stabK F E σ B (n + n) X₂ hL₂' g (fun w => ?_) (fun v => ?_)
      · rw [hθ₂ w, ← harch w]; exact h1 w
      · rw [hL₂]; exact h2 v
  have hcont : Continuous (GlobalTheory.IwLine.ofGAd σ X₂.J) := Continuous.subtype_mk continuous_subtype_val _
  have hKset : (K : Set (UA σ X₂.J)) =
      GlobalTheory.IwLine.ofGAd σ X₂.J '' (KAd σ X₂.Jᵀ X.L a : Set (GAd σ X₂.Jᵀ)) := by
    ext g
    constructor
    · intro hg
      refine ⟨(GlobalTheory.IwLine.ofGAd σ X₂.J).symm g, (key _).1 (by rwa [MulEquiv.apply_symm_apply]),
        MulEquiv.apply_symm_apply _ _⟩
    · rintro ⟨g', hg', rfl⟩
      exact (key g').2 hg'
  have hKc : IsCompact (K : Set (UA σ X₂.J)) := by
    rw [hKset]; exact (isCompact_KAd hcm).image hcont
  refine ⟨hKc, ?_⟩
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  haveI : T2Space (AE F E) := t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := AF F)
  refine iwasawaOf_of_isCompact continuous_subtype_val continuous_absE hKc fun g => ?_
  obtain ⟨p, k, hk, e⟩ := hI ((GlobalTheory.IwLine.ofGAd σ X₂.J).symm g)
  have hp : (GlobalTheory.IwLine.ofGAd σ X₂.J p) ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype := p.2
  refine ⟨⟨_, hp⟩, GlobalTheory.IwLine.ofGAd σ X₂.J k, (key k).2 hk, ?_⟩
  have := congrArg (GlobalTheory.IwLine.ofGAd σ X₂.J) e
  rw [MulEquiv.apply_symm_apply, map_mul] at this
  exact this
end GlobalTheory.DblIwasawa
