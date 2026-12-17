-- Prove2me | solution 1 for GlobalTheory.BadPt.FrobSpan.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:12.760489+00:00
-- url     : https://prove2.me/submissions/be1386d9-6f61-43b2-b703-a616943b64c5

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtension
import Theorems.hex_aa.hex_f6.Thm_GlobalTheory_BadPt_FrobSpan_exists_smul_eq
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_BadPt_FrobSpan_exists_smul_mem_of_mem_span
import Theorems.hex_b9.hex_3d.Thm_GlobalTheory_BadPt_FrobSpan_absFrob_rigOfOmega
import Theorems.hex_12.hex_29.Thm_GlobalTheory_BadPt_FrobSpan_absFrob_pullRig
import Theorems.hex_bc.hex_6e.Thm_GlobalTheory_BadPt_FrobSpan_rigToExt_pullRig
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_90.hex_3e.Thm_GlobalTheory_FrameFibre_exists_smul_eq
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_24.hex_a7.Thm_GlobalTheory_Idele_exists_smul_eq
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToExt
import Theorems.hex_65.hex_75.Thm_GlobalTheory_PDivGroup_liftSemi_vecExt_bijective
import Theorems.hex_c9.hex_13.Thm_GlobalTheory_PDivGroup_rigToExt_surjective
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_9f.hex_9c.Thm_GlobalTheory_Raynaud_IsExtension_baseChange
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Raynaud_IsFormalIso_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_UnifObj_exists_smul_eq
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_60.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_exists_smul_eq
import Theorems.hex_85.hex_7d.Thm_ReciprocityTheory_PGsh_L2_SecondCohomologyLattice_exists_smul_mem_of_mem_span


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
open CategoryTheory TensorProduct GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FrobSpan
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {Γ Δ : PDivGroup p R} {𝒜 : PDivGroup p K} [Module R 𝒜.RigExt] [IsScalarTower R K 𝒜.RigExt]
variable (hR : (p : R) = 0) (hK : (p : K) = 0) (κ : Γ.baseChange K ⟶ 𝒜) (π : 𝒜 ⟶ Δ.baseChange K)
namespace GlobalTheory.BadPt.FrobSpan
theorem _root_.solution (hπ : Function.Surjective (vecExtMap π)) {x : 𝒜.RigExt}
    (hx : x ∈ Submodule.span K (Set.range (absFrob hK 𝒜).rig)) :
    ∃ r : R, r ≠ 0 ∧ algebraMap R K r • x ∈
      (Submodule.span R (Set.range (absFrob hR Δ).rig)).map (pullRig π) := by
  refine exists_smul_mem_of_mem_span _ ?_ hx
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := hπ (𝒜.rigToExt x)
  haveI := IsLocalization.flat K (nonZeroDivisors R)
  obtain ⟨r, hr, v, hv⟩ := exists_smul_eq _ (Δ.liftSemi_vecExt_bijective K hR (.inl inferInstance)).2 u
  obtain ⟨y, rfl⟩ := Δ.rigToExt_surjective v
  obtain ⟨η, hη⟩ := (𝒜.exact_rigOfOmega_rigToExt (algebraMap R K r • x - pullRig π y)).1 (by
    rw [map_sub, rigToExt_pullRig, hv, map_smul, map_smul, hu, sub_self])
  have e := absFrob_rigOfOmega hK η
  rw [hη, map_sub, sub_eq_zero, map_smulₛₗ, frobRing_apply, ← map_pow, absFrob_pullRig hR] at e
  exact ⟨r ^ p, pow_ne_zero _ hr, _, Submodule.subset_span ⟨y, rfl⟩, e.symm⟩
end GlobalTheory.BadPt.FrobSpan
