-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.exists_eigBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:56.238389+00:00
-- url     : https://prove2.me/submissions/6b81c244-a66a-4868-a102-f65c61f041c6

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Definitions.hex_4f.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsOfGenericPointStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_71.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoordsStatement
import Definitions.hex_3e.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsReindexedStatement
import Definitions.hex_f6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPointStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_f5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsForComponent
import Theorems.hex_67.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_exists_proj
import Theorems.hex_e4.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_map_proj_eq
import Theorems.hex_71.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_span_map_eq_range
import Theorems.hex_86.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_mem_pull_iff
import Theorems.hex_84.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_mem_mcPts_rename
import Theorems.hex_5c.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_inter_isVBOn_char0
import Theorems.hex_33.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_exists_cst
import Theorems.hex_b1.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_isIntegrallyClosed_of_snc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_44.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_IsU_mul
import Theorems.hex_3c.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_IsU_one
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_37.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_unitAt_gp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates
import Theorems.hex_c3.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_exists_lieModel_pull
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_lat_eq_iSup_of_char0
import Theorems.hex_3d.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_normAt_id_elim
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_e9.hex_63.Thm_GlobalTheory_CompanionTheory_Relay_flag_model_common_refinement
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_2d.hex_80.Thm_GlobalTheory_T_coherent_lattice_closure
import Theorems.hex_4b.hex_db.Thm_GlobalTheory_T_complex_coords_reindexed
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_T_component_generic_is_generic_point
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_T_eigen_lattice_constant_rank
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_T_exists_coords_of_generic_point
import Theorems.hex_e1.hex_53.Thm_GlobalTheory_T_flag_model_common_refinement
import Theorems.hex_4c.hex_42.Thm_GlobalTheory_T_generic_point_factors_open
import Theorems.hex_db.hex_36.Thm_GlobalTheory_T_lie_omega_lattice_vector_bundle
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_T_segre_refine_line_bundles
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_T_snc_model_reindexed_coords
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_proved_CubePullSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open EigBase
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω₀ : Type) [Field Ω₀] [CharZero Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X), IsCptGen ξ₀ → ∃ (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k)) (y : (Σ k, J k) → Ω₀) (X : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω₀) ⟶ X) (f : X ⟶ Y.X) (cst : c.F →+* Ω₀) (t : SAB H X) (m : SABMap t Y.t f) (Li : Type) (_ : AddCommGroup Li) (_ : Module Ω₀ Li) (M : LieModel t.G ξ Li) (ρ : 𝓞 E →+* Module.End Ω₀ Li) (L : CMType H ⊕ CMType H → Lat ξ Li) (bd : Ideal (MRing J)), (∀ q : X, genPt ξ ⤳ q) ∧ CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) ∧ ξ ≫ f = ξ₀ ∧ ξ ≫ f ≫ Y.s = spMap (cst.comp (algebraMap (𝓞 c.F) c.F)) ∧ M.IsActOf t.act.act ρ ∧ (∀ s, (L s).IsVB (labelRk D s) (eigSp ρ (cst.comp (labelEmb c s)))) ∧ (∀ s (q : Cpt ξ), (∀ r : ℕ, r.Prime → ¬ InFibre ξ r q) → L s q = M.eigLat ρ (cst.comp (labelEmb c s)) q) ∧ Cmp.IsSncModel y D.dim bd ∧ ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) w, CoordsAt ξ y z w → (w ∈ mcPts bd ↔ f (centre z) ∉ abLocus Y.t.G) := by
  classical
  intro hRes E _ _ _ H D l Xo c Y Ω₀ _ _ ξ₀ hgen
  obtain ⟨K₀, _, J₀, _, y₀, X₀, ξ, f₀, bd₀, -, hall, htie, hξ, hsnc, hbd⟩ :=
    GlobalTheory.T.exists_coords_of_generic_point hRes E H D l Xo c Y Ω₀ ξ₀ hgen
  have hg : IsCptGen ξ := htie.gen
  obtain ⟨yp, hyp⟩ := GlobalTheory.T.generic_point_factors_open E H D l Xo c Y Ω₀ ξ₀ (GlobalTheory.T.component_generic_is_generic_point E H D l Xo c Y Ω₀ ξ₀ hgen)
  obtain ⟨cst, hcst⟩ := exists_cst Y yp
  obtain ⟨t, ⟨m⟩⟩ : ∃ t : SAB H X₀, Nonempty (SABMap t Y.t f₀) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.proved_CubePullSt f₀ Y.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨Li, _, _, ⟨M⟩⟩ := GlobalTheory.CompanionTheory.Ar.lieModel_exists _ t.G Ω₀ ξ
  obtain ⟨ρ, hact, -⟩ := GlobalTheory.CompanionTheory.Ar.lieModel_exists_unique_act _ t.G Ω₀ ξ Li M (𝓞 E) t.act.act t.act.hom
    t.act.one t.act.mul t.act.add
  have hcst₁ : ξ ≫ f₀ ≫ Y.s = spMap (cst.comp (algebraMap (𝓞 c.F) c.F)) := by
    rw [← Category.assoc, hξ, hyp, Category.assoc, hcst]
  obtain ⟨hfd, hrk⟩ := GlobalTheory.T.eigen_lattice_constant_rank E H D l Xo c Y X₀ Ω₀ ξ f₀ yp t m Li M ρ cst (hξ.trans hyp) hcst₁ hact
  have hint : ∀ q : Cpt ξ, (∀ r : ℕ, r.Prime → ¬ InFibre ξ r q) → IsIntegrallyClosed (regAt ξ q) :=
    fun q hq => isIntegrallyClosed_of_snc htie hsnc q hq
  have hvb := (GlobalTheory.T.lie_omega_lattice_vector_bundle X₀ Ω₀ ξ t.G Li M hg t.semi.smooth).1
  let V : CMType H ⊕ CMType H → Submodule Ω₀ Li := fun s => eigSp ρ (cst.comp (labelEmb c s))
  obtain ⟨hind, hsum⟩ := SatModel.lat_eq_iSup_of_char0 c t ξ hg cst M ρ hact hint
  have hspanTop : ∀ p, Submodule.span Ω₀ (M.lat p : Set Li) = ⊤ := by
    intro p
    obtain ⟨U, hU, b, hb, hf⟩ := hvb p trivial
    rw [(hf p trivial hU).2, Submodule.span_span_of_tower, hb]
  have hgp : Flat.ZLat.gp ξ ∈ {q : Cpt ξ | ∀ r : ℕ, r.Prime → ¬ InFibre ξ r q} := by
    intro r hr hn
    exact hn (Flat.ZLat.unitAt_gp hg (Nat.cast_ne_zero.2 hr.ne_zero))
  have htop : ⨆ s, V s = ⊤ := by
    rw [eq_top_iff, ← hspanTop (Flat.ZLat.gp ξ), Submodule.span_le]
    intro e he
    have he' : e ∈ M.lat (Flat.ZLat.gp ξ) := he
    rw [hsum _ hgp] at he'
    have hle : (⨆ s, M.lat.inter (V s) (Flat.ZLat.gp ξ)) ≤
        (⨆ s, V s).restrictScalars (regAt ξ (Flat.ZLat.gp ξ)) :=
      iSup_le fun s v hv => (le_iSup V s) hv.2
    exact hle he'
  obtain ⟨π, hπ₁, hπ₂, hπ₃⟩ := exists_proj V hind htop
  let L : CMType H ⊕ CMType H → Lat ξ Li := fun s => M.lat.map (π s)
  have hcoh : ∀ s, (L s).IsCohOn Set.univ := fun s =>
    (GlobalTheory.T.coherent_lattice_closure X₀ Ω₀ ξ Li Li M.lat M.lat Set.univ).2.1 (π s)
      ((GlobalTheory.T.coherent_lattice_closure X₀ Ω₀ ξ Li Li M.lat M.lat Set.univ).1 _ _ hvb)
  have hspan : ∀ s p, Submodule.span Ω₀ (L s p : Set Li) = V s := fun s p => by
    rw [span_map_eq_range (hspanTop p), hπ₃]
  have hLeq : ∀ s (p : Cpt ξ), (∀ r : ℕ, r.Prime → ¬ InFibre ξ r p) → L s p = M.lat.inter (V s) p :=
    fun s p hp => map_proj_eq hπ₁ hπ₂ (hsum p hp) s

  let x : ((k : K₀) → J₀ k) → Ω₀ := fun c' => ∏ k, y₀ ⟨k, c' k⟩
  have hover : ξ ≫ (specZIsTerminal.from X₀) = Spec.map (CommRingCat.ofHom (algebraMap ℤ Ω₀)) :=
    specZIsTerminal.hom_ext _ _
  have hw : ∃ l, x l ≠ 0 := by
    obtain ⟨l, hl⟩ := htie.cover (Flat.ZLat.gp ξ)
    exact ⟨l, hl.1⟩
  obtain ⟨κ', _, y0, M', g, hd, hN, hch, hflat, hnorm⟩ := GlobalTheory.T.flag_model_common_refinement ℤ Ω₀ ((k : K₀) → J₀ k) x
    (PModel.mk X₀ ξ (specZIsTerminal.from X₀) hover hall htie) Unit (fun _ => (k : K₀) → J₀ k) (fun _ => x)
    (CMType H ⊕ CMType H) (fun _ => Li) L V (fun _ => hw) hcoh hspan
  have hd' : GlobalTheory.CompanionTheory.Ar.Dominates M'.ξ ξ g (RingHom.id Ω₀) := hd
  have hξ' : M'.ξ ≫ g = ξ := by
    have : M'.ξ ≫ g = Spec.map (CommRingCat.ofHom (RingHom.id Ω₀)) ≫ ξ := hd'
    rw [this]
    simp
  have hg' : IsCptGen M'.ξ := M'.tie.gen
  obtain ⟨K₁, _, J₁, _, y₁, bk, bx, -, hbk, hy₁, tie₁, -⟩ := GlobalTheory.T.segre_refine_line_bundles ℤ Ω₀ κ' y0 M' K₀ J₀ y₀ Empty Empty.elim
    (hch ()) (fun a => a.elim)
  obtain ⟨t', ⟨m₁⟩⟩ : ∃ t' : SAB H M'.X, Nonempty (SABMap t' t g) := by
    obtain ⟨_, _, _, _, _, m₁, -⟩ := sabPull Out.proved_CubePullSt g t
    exact ⟨_, ⟨m₁⟩⟩
  obtain ⟨n, hn⟩ := sabComp pullCubComp E H Y.X X₀ M'.X Y.t t t' f₀ g m m₁
  obtain ⟨Ml, hMl, hlat, hactl⟩ := SatModel.exists_lieModel_pull t t' g m₁ M'.ξ M ρ hg hg' hd' hact
  have hnormAt : ∀ p : Cpt ξ, (∀ r : ℕ, r.Prime → ¬ InFibre ξ r p) → NormAt M'.ξ g (RingHom.id Ω₀) p := by
    intro p hp
    refine hnorm p (fun _ => htie.cover p) fun s => ?_
    obtain ⟨U, hU, b, -, hf⟩ := inter_isVBOn_char0 c t ξ hg cst M ρ hact hint s p hp
    refine ⟨_, b, (hf p hp hU).1, ?_⟩
    rw [hLeq s p hp]
    exact (hf p hp hU).2
  have hdown : ∀ (q : Cpt M'.ξ), (∀ r : ℕ, r.Prime → ¬ InFibre M'.ξ r q) → ∀ h : genPt ξ ⤳ g q.1,
      ∀ r : ℕ, r.Prime → ¬ InFibre ξ r ⟨g q.1, h⟩ := by
    intro q hq h r hr hn
    obtain ⟨h', -, h2⟩ := RegAtDom.regAt_dominates X₀ Ω₀ ξ M'.X Ω₀ M'.ξ g (RingHom.id Ω₀) hd' q
    exact hn (h2 hg' _ (natCast_mem _ r) (not_not.1 (hq r hr)))
  have hreg : ∀ q' : Cpt M'.ξ, (∀ r : ℕ, r.Prime → ¬ InFibre M'.ξ r q') → ∀ h : genPt ξ ⤳ g q'.1,
      regAt M'.ξ q' = regAt ξ ⟨g q'.1, h⟩ := fun q hq h =>
    (SatModel.normAt_id_elim hg (hint _ (hdown q hq h)) (hnormAt _ (hdown q hq h))).1 q rfl
  have huniq : ∀ q₁ q₂ : Cpt M'.ξ, (∀ r : ℕ, r.Prime → ¬ InFibre M'.ξ r q₁) → g q₁.1 = g q₂.1 → q₁ = q₂ := by
    intro q₁ q₂ hq e
    obtain ⟨h, -⟩ := RegAtDom.regAt_dominates X₀ Ω₀ ξ M'.X Ω₀ M'.ξ g (RingHom.id Ω₀) hd' q₁
    exact (SatModel.normAt_id_elim hg (hint _ (hdown q₁ hq h)) (hnormAt _ (hdown q₁ hq h))).2 q₁ q₂ rfl e.symm
  let v : (Σ k, J₀ k) → Σ k, J₁ k := fun p => ⟨bk p.1, bx p.1 p.2⟩
  refine ⟨K₁, inferInstance, J₁, inferInstance, y₁, M'.X, M'.ξ, g ≫ f₀, cst, t', n, Li, inferInstance, inferInstance,
    Ml, ρ, fun s => (L s).pull M'.ξ g (AddMonoidHom.id Li), bd₀.map (MvPolynomial.rename v), M'.all, tie₁, ?_, ?_, hactl,
    ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hξ', hξ]
  · have e : M'.ξ ≫ (g ≫ f₀) ≫ Y.s = (M'.ξ ≫ g) ≫ f₀ ≫ Y.s := by simp only [Category.assoc]
    rw [e, hξ']
    exact hcst₁
  · intro s
    have h := hflat s
    rw [hrk s] at h
    exact h
  · intro s q hq
    obtain ⟨h, -⟩ := RegAtDom.regAt_dominates X₀ Ω₀ ξ M'.X Ω₀ M'.ξ g (RingHom.id Ω₀) hd' q
    have hr := hreg q hq h
    have hp := hdown q hq h
    ext e
    show e ∈ (L s).pull M'.ξ g (AddMonoidHom.id Li) q ↔ e ∈ Ml.lat q ∧ e ∈ eigSp ρ (cst.comp (labelEmb c s))
    rw [hlat, mem_pull_iff _ q h hr, mem_pull_iff _ q h hr, hLeq s _ hp]
    exact Iff.rfl
  · exact GlobalTheory.T.snc_model_reindexed_coords X₀ M'.X Ω₀ ξ M'.ξ g K₀ J₀ y₀ K₁ J₁ y₁ bk bx D.dim bd₀ hall M'.all htie tie₁ hξ' hy₁ hreg huniq hsnc
  · intro z w hw
    have hw₁ := GlobalTheory.T.complex_coords_reindexed X₀ M'.X Ω₀ ξ M'.ξ g K₀ J₀ y₀ K₁ J₁ y₁ bk bx z w hall M'.all hg' hξ' hy₁ hreg hw
    have hne : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 := fun k => (hw.1 k).imp fun _ h => h.ne_zero
    have hne' : ∀ k, ∃ i, w (v ⟨k, i⟩) ≠ 0 := fun k => (hw₁.1 k).imp fun _ h => h.ne_zero
    rw [mem_mcPts_rename v bd₀ w hne hne']
    refine (show (fun p => w (v p)) ∈ mcPts bd₀ ↔ _ from hbd (z ≫ g) _ hw₁).trans ?_
    have hc : f₀ (centre (z ≫ g)) = (g ≫ f₀) (centre z) := rfl
    rw [hc]
end GlobalTheory.CompanionTheory.Ar
