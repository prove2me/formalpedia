-- Prove2me | solution 1 for GlobalTheory.FrobFilt.exists_pres_isFrob_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:18.009493+00:00
-- url     : https://prove2.me/submissions/b2cc7116-6673-4889-a564-677dc70be010

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_e9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExists
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
import Theorems.hex_19.hex_99.Thm_GlobalTheory_FrobPow_powHom_comp
import Theorems.hex_c7.hex_0c.Thm_GlobalTheory_FrobFilt_isFrob_cokernel_powHom
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_b9.hex_2d.Thm_GlobalTheory_FlagRoot_isIso_genRes_smulHom
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_68.Thm_GlobalTheory_FrobFilt_isFrob_iff
import Theorems.hex_ff.hex_90.Thm_GlobalTheory_FrobFilt_kills_of_iso
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_a2.hex_b5.Thm_P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LB
open GlobalTheory GlobalTheory.FrobFilt
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobPow
namespace GlobalTheory.FrobFilt
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
    (B : GlobalTheory.Vert.Model O), ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ R : Pres B, R.r = 1 →
    Kills g R.mod → ∃ R' : Pres B, IsFrob p R.mod R'.mod := by
  intro O _ _ _ p _ _ _ B g hg R hr hk
  have hmono := Pres.mono_ψ O B R
  obtain ⟨r, E, E', vb, vb', ψ, iso⟩ := R
  obtain rfl : r = 1 := hr
  have hM := vb.isLB_det
  have hL := vb'.isLB_det
  let ψ₀ : toMod (VB.det E' 1) ⟶ toMod (VB.det E 1) := vb'.isoDet.inv ≫ ψ ≫ vb.isoDet.hom
  haveI : Mono ψ := hmono
  haveI : Mono ψ₀ := inferInstance
  have e : cokernel ψ ≅ cokernel ψ₀ :=
    cokernel.mapIso _ _ vb'.isoDet vb.isoDet (by rw [Iso.hom_inv_id_assoc])
  have hk₀ : smulHom (cokernel ψ₀) g = 0 := kills_of_iso hk e
  let φ : toMod (VB.det E 1) ⟶ toMod (VB.det E' 1) :=
    Abelian.monoLift ψ₀ (smulHom _ g) (by rw [smulHom_comp, hk₀, comp_zero])
  have h₁ : φ ≫ ψ₀ = smulHom _ g := Abelian.monoLift_comp _ _ _
  have h₂ : ψ₀ ≫ φ = smulHom _ g := by
    rw [← cancel_mono ψ₀, Category.assoc, h₁, smulHom_comp]
  have hroot : IsRootOfP p (g ^ p) 1 := by
    obtain ⟨u, hu⟩ := hg
    exact ⟨u, by rw [pow_one, hu]⟩
  have i₁ := FlagRoot.isIso_genRes_smulHom one_pos hroot (toMod (pwN (VB.det E 1) p))
  have i₂ := FlagRoot.isIso_genRes_smulHom one_pos hroot (toMod (pwN (VB.det E' 1) p))
  rw [← powHom_comp p hM hL φ ψ₀ g h₁, Functor.map_comp] at i₁
  rw [← powHom_comp p hL hM ψ₀ φ g h₂, Functor.map_comp] at i₂
  haveI : Epi (B.genRes.map (powHom p hL ψ₀)) := epi_of_epi (B.genRes.map (powHom p hM φ)) _
  haveI : Mono (B.genRes.map (powHom p hL ψ₀)) := mono_of_mono _ (B.genRes.map (powHom p hM φ))
  refine ⟨⟨1, _, _, VB.isVB_toMod (isLB_pwN p hM), VB.isVB_toMod (isLB_pwN p hL),
    powHom p hL ψ₀, isIso_of_mono_of_epi _⟩, ?_⟩
  obtain ⟨f⟩ := isFrob_iff.1 (isFrob_cokernel_powHom p hL hM ψ₀ φ hg h₁)
  exact isFrob_iff.2 ⟨f ≪≫ (frob p B).mapIso e.symm⟩
end GlobalTheory.FrobFilt
