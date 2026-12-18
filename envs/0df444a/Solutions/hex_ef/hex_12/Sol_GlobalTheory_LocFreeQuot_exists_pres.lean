-- Prove2me | solution 1 for GlobalTheory.LocFreeQuot.exists_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:00:19.753355+00:00
-- url     : https://prove2.me/submissions/5f20e87d-07ac-4ac8-9834-fed1363ce50e

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Theorems.hex_40.hex_de.Thm_GlobalTheory_LocFreeQuot_smulHom_eq_zero
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_LocFreeQuot_isFiniteQC
import Theorems.hex_ea.hex_ab.Thm_GlobalTheory_LocFreeQuot_of_iso
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_e4.hex_6e.Thm_GlobalTheory_FrobFilt_ExtPres_exists_epi_of_isAmpleLB
import Theorems.hex_24.hex_fd.Thm_GlobalTheory_FrobFilt_ExtPres_isVB_kernel
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_FrobFilt_NoEmb_of_iso
import Theorems.hex_9e.hex_41.Thm_GlobalTheory_GenSpread_exists_isAmpleLB
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_aa.hex_7e.Thm_GlobalTheory_QCoh_exact_map_pullback
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_QCoh_mono_pullback_map
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_c7.hex_88.Thm_GlobalTheory_ShFam_Pad_exists_isAmpleLB
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2e.hex_f3.Thm_GlobalTheory_VB_isFrame_restrict_iff
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_VB_isVB_freeModule_fin
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_69.hex_06.Thm_P2M_GlobalTheory_FrobFilt_ExtPres_mono___114696737d8f
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
noncomputable section
open GlobalTheory GlobalTheory.LocFreeQuot
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  {B : GlobalTheory.Vert.Model O} {g : Γ(B.X, ⊤)} {F : B.X.Modules}
namespace GlobalTheory.LocFreeQuot
theorem _root_.solution (h : LocFreeMod g F) {c : Γ(B.X, ⊤)} {a : O} (ha : a ≠ 0) (hc : g * c = B.const a) :
    ∃ P : Pres B, Nonempty (P.mod ≅ F) := by
  have := isFiniteQC h
  obtain ⟨L, hL⟩ := B.exists_isAmpleLB
  obtain ⟨k, E, φ, hE, hφ⟩ := FrobFilt.ExtPres.exists_epi_of_isAmpleLB hL F
  have := hE.isFiniteQC
  have hmono (r : ℕ) : Mono (smulHom (freeModule B.X (Fin r)) g) := by
    have : Mono (smulHom (freeModule B.X (Fin r)) (B.const a)) :=
      FrobFilt.ExtPres.mono_ψ ⟨r, _, _, VB.isVB_freeModule_fin _ r, VB.isVB_freeModule_fin _ r, _,
        Vert.Model.isIso_genRes_map_smulHom _ ha⟩
    rw [← hc, mul_comm, smulHom_mul] at this
    exact mono_of_mono _ (smulHom _ c)
  have hK : VB.IsVB (kernel φ) k := by
    intro x
    obtain ⟨U, r, hx, ⟨e⟩⟩ := h x
    have := hmono r
    let R := Scheme.Modules.pullback U.ι
    have : Mono (R.map (smulHom (freeModule B.X (Fin r)) g)) := mono_pullback_map _ _
    let e' : R.obj F ≅ cokernel (R.map (smulHom (freeModule B.X (Fin r)) g)) := e ≪≫ PreservesCokernel.iso R _
    have h₁ := FrobFilt.ExtPres.isVB_kernel _ (R.map φ ≫ e'.hom) (hE.pullback U.ι)
      ((VB.isVB_freeModule_fin _ r).pullback U.ι) ((VB.isVB_freeModule_fin _ r).pullback U.ι)
    let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
    have : Epi S.g := hφ
    have hS := (exact_map_pullback U.ι (ShortComplex.exact_kernel φ)).1
    have : Mono (S.map R).f := mono_pullback_map _ (kernel.ι φ)
    have e₁ : kernel (R.map φ) ≅ R.obj (kernel φ) :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit _) hS.fIsKernel
    have h₂ := h₁.of_iso (kernelCompMono (R.map φ) e'.hom ≪≫ e₁ ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm)
    obtain ⟨V, s, hV, hs⟩ := h₂ ⟨x, hx⟩
    exact ⟨U.ι ''ᵁ V, s, ⟨⟨x, hx⟩, hV, rfl⟩, (VB.isFrame_restrict_iff U.ι s).1 hs⟩
  have e' : cokernel (kernel.ι φ) ≅ F := IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel φ))
  have hz : IsZero (B.genRes.obj F) := by
    have := Vert.Model.isIso_genRes_map_smulHom F ha
    rw [← hc, smulHom_mul, smulHom_eq_zero h, comp_zero, Functor.map_zero] at this
    exact IsZero.of_mono_zero _ (B.genRes.obj F)
  have hm : Mono (B.genRes.map (kernel.ι φ)) := mono_pullback_map _ _
  have he : Epi (B.genRes.map (kernel.ι φ)) := Preadditive.epi_of_isZero_cokernel _
    ((hz.of_iso (B.genRes.mapIso e')).of_iso (PreservesCokernel.iso B.genRes (kernel.ι φ)).symm)
  exact ⟨⟨k, E, kernel φ, hE, hK, kernel.ι φ, isIso_of_mono_of_epi _⟩, ⟨e'⟩⟩
end GlobalTheory.LocFreeQuot
