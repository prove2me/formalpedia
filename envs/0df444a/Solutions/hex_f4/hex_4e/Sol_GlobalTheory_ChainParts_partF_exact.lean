-- Prove2me | solution 1 for GlobalTheory.ChainParts.partF_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:07:31.745718+00:00
-- url     : https://prove2.me/submissions/a793d37e-ad27-48ce-81dd-1d9d832f8788

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExact
import Theorems.hex_bc.hex_3b.Thm_GlobalTheory_ChainParts_PartExact_exact_of_retract
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_ChainParts_PartExact_mono_of_retract
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_ChainParts_PartExact_epi_of_retract
import Theorems.hex_07.hex_b9.Thm_P2M_GlobalTheory_ChainParts_PartExact_map___1def10fc4221
import Theorems.hex_2f.hex_25.Thm_P2M_GlobalTheory_ChainParts_PartExact___proj_0763b1b60615
import Theorems.hex_01.hex_f7.Thm_GlobalTheory_ChainParts_PartExact_exists_retract
import Theorems.hex_b2.hex_6c.Thm_GlobalTheory_ChainParts_PartExact_idem_cokernel
import Theorems.hex_30.hex_86.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_retract
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5d.hex_9c.Thm_GlobalTheory_Ex_ThetaDescent_exists_retract
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_fb.hex_97.Thm_GlobalTheory_HilbertFamily_exists_retract
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
noncomputable section
open GlobalTheory GlobalTheory.ChainParts
open PartExact
namespace GlobalTheory.ChainParts
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ] {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ) (hidem : ∀ M : AM B Λ, IsAdd M → eA M c a ≫ eA M c a = eA M c a), (∀ (M : AM B Λ) (g : Γ(B.X, ⊤)), (partF c a).map (smulA M g) = smulHom ((partF c a).obj M) g) ∧
    (∀ S : ShortComplex (AM B Λ), S.ShortExact → IsAdd S.X₁ → IsAdd S.X₂ → IsAdd S.X₃ →
      (S.map (partF c a)).ShortExact) ∧
    (∀ {M N : AM B Λ} (f : M ⟶ N), IsAdd M → IsAdd N →
      Nonempty ((partF c a).obj (cokernel f) ≅ cokernel ((partF c a).map f))) ∧
    (∀ M : AM B Λ, IsAdd M → ∃ (i : (partF c a).obj M ⟶ M.V) (q : M.V ⟶ (partF c a).obj M), i ≫ q = 𝟙 _) := by
  intro O _ _ _ B Λ _ n c a hidem
  refine ⟨fun M g => ?_, fun S hS h₁ h₂ h₃ => ?_, fun {M N} f hM hN => ?_, fun M hM => ?_⟩
  · rw [← cancel_mono (partι c a M), map_ι]
    first | exact (smulHom_comp _ _).symm | exact smulHom_comp _ _
  · obtain ⟨φ, ψ, h⟩ := exists_retract c a S (hidem _ h₁) (hidem _ h₂) (hidem _ h₃)
    have hT := hS.map_of_exact (Action.forget B.X.Modules Λ)
    haveI := hT.mono_f
    haveI := hT.epi_g
    exact { exact := exact_of_retract φ ψ h hT.exact, mono_f := mono_of_retract φ ψ h, epi_g := epi_of_retract φ ψ h }
  · let S : ShortComplex (AM B Λ) := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    obtain ⟨φ, ψ, h⟩ := exists_retract c a S (hidem _ hM) (hidem _ hN) (idem_cokernel c a f (hidem _ hN))
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
    have hT := hS.map (Action.forget B.X.Modules Λ)
    haveI : Epi (S.map (Action.forget B.X.Modules Λ)).g :=
      inferInstanceAs (Epi ((Action.forget B.X.Modules Λ).map (cokernel.π f)))
    haveI := epi_of_retract φ ψ h
    exact ⟨(exact_of_retract φ ψ h hT).gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)⟩
  · exact ⟨partι c a M, proj c a M (hidem M hM), ι_proj c a M _⟩
end GlobalTheory.ChainParts
