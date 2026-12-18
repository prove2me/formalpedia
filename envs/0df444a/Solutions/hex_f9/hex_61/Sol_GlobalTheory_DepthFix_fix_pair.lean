-- Prove2me | solution 1 for GlobalTheory.DepthFix.fix_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:50.969501+00:00
-- url     : https://prove2.me/submissions/d858ad50-c945-40db-acab-0f4d4e321c06

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctions
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenOfLocalComponentsFiniteAdelicPair
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifi
import Definitions.hex_c3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentComponentMemFrameStabilizer
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSubProdLe
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Theorems.hex_ed.hex_93.Thm_GlobalTheory_DepthFix_om_split_cong
import Theorems.hex_1c.hex_e0.Thm_GlobalTheory_DepthFix_exp_lt_one
import Theorems.hex_d0.hex_c1.Thm_GlobalTheory_DepthFix_inStabAt_of_St
import Theorems.hex_ba.hex_72.Thm_GlobalTheory_DepthFix_smAt_cong
import Theorems.hex_06.hex_26.Thm_GlobalTheory_DepthFix_smAt_piece
import Theorems.hex_dd.hex_e9.Thm_GlobalTheory_DepthFix_det_cong
import Theorems.hex_dc.hex_8c.Thm_GlobalTheory_DepthFix_smAt_act
import Theorems.hex_7a.hex_fc.Thm_GlobalTheory_DepthFix_mem_orthogonal_frame_iff
import Theorems.hex_20.hex_f7.Thm_GlobalTheory_DepthFix_aa_int
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_DepthFix_mem_hatMx_of_sm
import Theorems.hex_73.hex_69.Thm_GlobalTheory_DepthFix_ext_cpt
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_0d.hex_10.Thm_Formalism_IndefR_U2_u2
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2e.hex_a2.Thm_Formalism_L2_DIV_frame_exists_alt
import Theorems.hex_13.hex_74.Thm_Formalism_L2_DIV_stabilizer_eq_stabilizer_lattice
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_8c.hex_7f.Thm_GlobalTheory_ChiGrid_Places_depth_pos
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_ChiGrid_mem_congLev
import Theorems.hex_96.hex_db.Thm_GlobalTheory_CompStab_component_mem_St
import Theorems.hex_8f.hex_a2.Thm_GlobalTheory_ConjAdjWeil_isSplitIdem_conj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_2a.hex_86.Thm_GlobalTheory_FinPl_LatMem_mem_latO_iff
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_6f.hex_67.Thm_GlobalTheory_IdemSupport_smul_mix
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_d5.hex_5b.Thm_GlobalTheory_PlaceProduct_eigen_of_local_components
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_RowLatChi_int_of_mem_latO
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_eb.hex_38.Thm_GlobalTheory_StdFrames_comp_toAd
import Theorems.hex_e0.hex_86.Thm_GlobalTheory_StdFrames_cpt_of_isIdemAt
import Theorems.hex_43.hex_09.Thm_GlobalTheory_SuppLocal_supp_iff
import Theorems.hex_89.hex_15.Thm_GlobalTheory_VacStabFixed_place_comp
import Theorems.hex_2c.hex_5b.Thm_GlobalTheory_VacStabFixed_supp_iff
import Theorems.hex_b5.hex_e6.Thm_GlobalTheory_VacStabFixed_vacFixedAt
import Theorems.hex_d0.hex_d0.Thm_GlobalTheory_VecInvInert_mem_place_iff
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_7b.hex_36.Thm_GlobalTheory_VecInv_mem_latO_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.SepRows GlobalTheory.StdFrames Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DepthFix
variable {D : D7}
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts}
set_option maxHeartbeats 2000000
namespace GlobalTheory.DepthFix
theorem _root_.solution {μ₀ : T₀} (hL : L.Is μ₀) (hq : OffQ D) (G : GridData L sc) {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (cS : DepthLe G χS)
    (cT : DepthLe G χT) {Γ : AddSubgroup (WO S T)}
    (hΓ : ∀ u ∈ latO S T (ΛS : Set _) (ΛT : Set _) fun _ => True,
      (∀ e : AE D, IsIdemSum e G.pl.W0 → e • u ∈ hatMx (G.modul • homLat ΛS ΛT)) → u ∈ Γ)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hv : IsLatVac (heisO ψ S T) Γ f) {g : GA D S} {h : GA D T}
    (g0 : g ∈ GfC S) {JS : Matrix (Fin S.rank) (Fin S.rank) D.host.E} (gc : Lev.finE S g ∈ congLev D.sp.cm JS ΛS G.modul)
    (h0 : h ∈ GfC T) {JT : Matrix (Fin T.rank) (Fin T.rank) D.host.E} (hc : Lev.finE T h ∈ congLev D.sp.cm JT ΛT G.modul) :
    om (g, h) f = f := by
  have g1 := (mem_congLev.1 gc).2.1
  have g2 := (mem_congLev.1 gc).2.2
  have h1 := (mem_congLev.1 hc).2.1
  have h2 := (mem_congLev.1 hc).2.2
  obtain ⟨βS, hβS⟩ := frame_exists_alt D.host.F D.host.E _ ΛS hS.1
  obtain ⟨βT, hβT⟩ := frame_exists_alt D.host.F D.host.E _ ΛT hT.1
  rw [← stabilizer_eq_stabilizer_lattice _ _ _ _ _ hβS] at g1
  rw [← stabilizer_eq_stabilizer_lattice _ _ _ _ _ hβT] at h1
  have key := GlobalTheory.PlaceProduct.eigen_of_local_components D S T om f (hW.om_cont f hf) g g0 h h0 ∅ (fun _ => 1)
    (fun _ _ => rfl) fun v ε hε g' h' hg' hh' => ?_
  · rwa [Finset.prod_empty, one_smul] at key
  rw [one_smul]
  have hεε := GlobalTheory.IdemSupport.place_idem (comp_toAd D) hε
  obtain ⟨p0, p1, p2⟩ := GlobalTheory.IdemSupport.place_comp (comp_toAd D) hε
  have g1' := GlobalTheory.CompStab.component_mem_St D S βS g g' _ hεε g1 hg'
  have h1' := GlobalTheory.CompStab.component_mem_St D T βT h h' _ hεε h1 hh'
  have sg : GlobalTheory.WeilParts.SuppPl ε S g' := (GlobalTheory.IdemSupport.supp_iff _ _).2 (GlobalTheory.IdemSupport.smul_mix hεε hg')
  have sh : GlobalTheory.WeilParts.SuppPl ε T h' := (GlobalTheory.IdemSupport.supp_iff _ _).2 (GlobalTheory.IdemSupport.smul_mix hεε hh')
  by_cases hvS : v ∈ G.pl.S0
  · obtain ⟨e, he⟩ := G.pl.w_split v hvS
    have hu := G.pl.under_w hvS
    have hwW : G.pl.w v ∈ G.pl.W0 := (mem_orthogonal_frame_iff G).2 ⟨v, hvS, rfl⟩
    have hb : e + cA D e = algebraMap (AF D.host.F) (AE D) ε := by
      obtain ⟨-, ε', k1, k2⟩ := GlobalTheory.IdemSupport.of_isPrimeIdem (comp_toAd D) (Or.inl ⟨he, rfl⟩)
      rw [hu] at k1
      rw [k2, GlobalTheory.IdemSupport.placeIdem_unique k1 hε]
    have hm : G.modul ≤ (G.pl.w v).asIdeal ^ G.pl.depth sc v := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hvS)
    have mg := smAt_piece (p1 _ hu) hg' (smAt_cong hβS g2 hm)
    have mh := smAt_piece (p1 _ hu) hh' (smAt_cong hβT h2 hm)
    have hc := (exp_lt_one (G.pl.depth_pos sc v)).le
    have hsum : ∀ e₀, IsIdemSum e₀ G.pl.W0 → e₀ * e = e ∧ e₀ * cA D e = 0 := fun e₀ he₀ => by
      obtain ⟨q0, q1, -⟩ := Comparison₂.cpt_idemSum he₀
      obtain ⟨d1, d2⟩ := cpt_of_isIdemAt he
      have k : e₀ * e = e := by
        refine ext_cpt ?_ fun Q => ?_
        · rw [RingHom.map_mul, q0, zero_mul, GlobalTheory.SplitScalar.infPart_splitIdem he.1]
        · rw [RingHom.map_mul, RingHom.map_mul]
          by_cases hQ : Q = G.pl.w v
          · rw [hQ, q1 _ hwW, one_mul]
          · rw [d2 Q hQ, mul_zero]
      refine ⟨k, ?_⟩
      rw [← k, RingHom.map_mul, ← mul_assoc, he₀.2, zero_mul]
    have hlat := GlobalTheory.VecInv.mem_latO_iff hβS hβT g1' h1'
    have v1 : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
        IsHalf e u → heisO ψ S T (actO S T g' h' u - u) f = f := by
      intro u hu hh
      have hd : IsHalf e (actO S T g' h' u - u) :=
        GlobalTheory.SplitScalar.isHalf_sub (GlobalTheory.SplitHecke.isHalf_actO g' h' hh) hh
      have hd' : e • (actO S T g' h' u - u) = actO S T g' h' u - u := (GlobalTheory.SplitScalar.isHalf_iff _ _).1 hd
      have hm : actO S T g' h' u - u ∈ hatMx (G.modul • homLat ΛS ΛT) :=
        mem_hatMx_of_sm G hβS hβT hvS he hd (smAt_act g1' mg mh
          (GlobalTheory.RowLatChi.int_of_mem_latO hS hβS hβT _ (aa_int hL hq G hwW) hu))
      refine hv.2 e he.1 _ (hΓ _ (sub_mem ((hlat u).1 hu) hu) fun e₀ he₀ => ?_) hd
      rw [← hd', smul_smul, (hsum e₀ he₀).1, hd']
      exact hm
    have v2 : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
        IsHalf (cA D e) u → heisO ψ S T u f = f := by
      intro u hu hh
      have hh' : cA D e • u = u := (GlobalTheory.SplitScalar.isHalf_iff _ _).1 hh
      refine hv.2 _ (GlobalTheory.SplitScalar.isSplitIdem_conj he.1) u (hΓ u hu fun e₀ he₀ => ?_) hh
      rw [← hh', smul_smul, (hsum e₀ he₀).2, zero_smul]
      exact zero_mem _
    have k := om_split_cong hW hS hT he.1 (fun i j => by rw [hb]; exact sg i j) (fun i j => by rw [hb]; exact sh i j) hlat
      (GlobalTheory.VecInv.isDetAt_detAt e he.1.1 S g') (GlobalTheory.VecInv.isDetAt_detAt e he.1.1 T h') hf v1 v2
    rwa [splitFacO, cT.2 v hvS e he _ _ (GlobalTheory.VecInv.isDetAt_detAt e he.1.1 S g') (det_cong hc mg),
      cS.2 v hvS e he _ _ (GlobalTheory.VecInv.isDetAt_detAt e he.1.1 T h') (det_cong hc mh), inv_one, mul_one, Circle.coe_one,
      one_smul] at k
  · have hle : ∀ u ∈ latO S T (ΛS : Set _) (ΛT : Set _) (fun w => w = v), u ∈ Γ := fun u hu => by
      obtain ⟨u1, u2⟩ := (GlobalTheory.VecInvInert.mem_place_iff hε u).1 hu
      refine hΓ u u1 fun e₀ he₀ => ?_
      obtain ⟨q0, -, q2⟩ := Comparison₂.cpt_idemSum he₀
      have k : e₀ * algebraMap (AF D.host.F) (AE D) ε = 0 := by
        refine ext_cpt ?_ fun Q => ?_
        · rw [RingHom.map_mul, q0, zero_mul, RingHom.map_zero]
        · rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_zero, RingHom.map_zero]
          by_cases hQ : Q ∈ G.pl.W0
          · obtain ⟨v', hv', rfl⟩ := (mem_orthogonal_frame_iff G).1 hQ
            have : cpt (D := D) (G.pl.w v') (toEAf D (algebraMap (AF D.host.F) (AE D) ε)) = 0 :=
              p2 _ fun h => hvS (h ▸ (G.pl.under_w hv').symm ▸ hv')
            rw [this, mul_zero]
          · rw [q2 Q hQ, zero_mul]
      rw [← u2, smul_smul, k, zero_smul]
      exact zero_mem _
    exact GlobalTheory.VacStabFixed.vacFixedAt D v ψ S T χS χT om hW (cS.1 v hvS) (cT.1 v hvS) ΛS ΛT hS hT f hf
      ⟨fun u hu => hv.1 u (hle u hu), fun e he u hu => hv.2 e he u (hle u hu)⟩ g' h'
      (inStabAt_of_St hβS hε sg g1') (inStabAt_of_St hβT hε sh h1')
end GlobalTheory.DepthFix
