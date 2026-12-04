-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ChartLevel.exists_gLevH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:41.196554+00:00
-- url     : https://prove2.me/submissions/a37833f3-a2d9-4b2d-99b4-811c307023d2

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Theorems.hex_2e.hex_be.Thm_GlobalTheory_Mem_Col2_ChartLevel_chi_eq_prod
import Theorems.hex_4f.hex_47.Thm_GlobalTheory_Mem_Col2_ChartLevel_exists_lift
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_8e.hex_d3.Thm_Formalism_L2_Forms_FormsTied_chi_unit
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_60.hex_c7.Thm_Formalism_UG_P_afsplit_mem_stdLat
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChartLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.L2.Forms Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {gp : Fin 2 → ℕ}
namespace GlobalTheory.Mem.Col2.ChartLevel
theorem _root_.solution (S : StepLevel F E σ J T f bad) (G : GLoc F E σ gp) (hg0 : ∀ j, gp j ≠ 0) (hg : Nat.Coprime (gp 0) (gp 1))
    (hbad : ∀ v ∈ bad, (gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal)
    (hL : ∀ j (v : HeightOneSpectrum (𝓞 F)), (gp j : 𝓞 F) ∈ v.asIdeal →
      latS (F := F) (v.adicCompletion F) (intV E v) S.Lb = Formalism.UG.stdLat (intV E v))
    (hK : ∀ j v h (x : levelVL σ J v S.Lb), redHom G j v h J (hL j v h) x = 1 →
      ∃ hx : emb v x.1 ∈ S.U, S.chi ⟨_, hx⟩ = 1) :
    ∃ (H : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp j : 𝓞 F) ∈ v.asIdeal → Subgroup (GL (Fin n) (kv F v)))
      (lam : ∀ j v h, H j v h →* ℂˣ), Nonempty (GLevH S G H lam) := by
  classical
  let r : ∀ j (v : HeightOneSpectrum (𝓞 F)), (gp j : 𝓞 F) ∈ v.asIdeal → (S.Uloc v →* GL (Fin n) (kv F v)) :=
    fun j v h => (redHom G j v h J (hL j v h)).comp (Subgroup.inclusion (S.Uloc_lev v))
  have hlam : ∀ j v h, ∃ lam : (r j v h).range →* ℂˣ, ∀ x, lam ((r j v h).rangeRestrict x) = (S.chi (embU S v x))⁻¹ :=
    fun j v h => exists_lift (r j v h) (S.chi.comp (embU S v)) fun x hx => (hK j v h _ hx).2
  choose lam hlam using hlam
  have hfin : ∀ j, {v : HeightOneSpectrum (𝓞 F) | (gp j : 𝓞 F) ∈ v.asIdeal}.Finite := fun j => by
    have h0 : Ideal.span {(gp j : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hg0 j
    refine (Ideal.finite_factors h0).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 hv
  have hdis : Disjoint {v : HeightOneSpectrum (𝓞 F) | (gp 0 : 𝓞 F) ∈ v.asIdeal} {v | (gp 1 : 𝓞 F) ∈ v.asIdeal} := by
    rw [Set.disjoint_left]
    intro v h0 h1
    obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 hg).map (Int.castRingHom (𝓞 F))
    simp only [eq_intCast, Int.cast_natCast] at e
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ h0) (Ideal.mul_mem_left _ _ h1)))
  have hchi : ∀ x : S.U, S.chi x = ∏ v ∈ ((hfin 0).union (hfin 1)).toFinset, S.chi (embU S v (cmp S v x)) := fun x =>
    chi_eq_prod S _ x fun w hw hn => absurd (((hfin 0).union (hfin 1)).mem_toFinset.2 (hbad w hw)) hn
  refine ⟨fun j v h => (r j v h).range, lam, ⟨
    { fr := fun _ _ _ => 1
      fr_lat := fun j v h x => ?_
      mem := fun j v h x hx => ?_
      red := fun j v h x => (r j v h).rangeRestrict (cmp S v x)
      red_eq := fun j v h x => rfl
      chi_eq := fun x => ?_
      chi_unit := fun x => ?_ }⟩⟩
  · rw [hL j v h, inv_one, Units.val_one, Matrix.one_mulVec]
    simp only [afsplit_mem_stdLat]
    constructor
    · rintro ⟨y, hy, e⟩ b
      rw [← e b]
      exact ((mem_intV_iff G j v h _).1 (hy b)).1
    · intro hx
      refine ⟨fun b => (G.sp j v h).symm (x b, 0), fun b => (mem_intV_iff G j v h _).2 ?_, fun b => ?_⟩
      · rw [RingEquiv.apply_symm_apply]
        exact ⟨hx b, zero_mem _⟩
      · exact congrArg Prod.fst ((G.sp j v h).apply_symm_apply _)
  · constructor
    · intro hU
      exact ⟨r j v h ⟨x, hU⟩, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, e⟩
      have e1 : redHom G j v h J (hL j v h) ⟨y.1, S.Uloc_lev v y.2⟩ = redHom G j v h J (hL j v h) ⟨x, hx⟩ := Units.ext e
      obtain ⟨h1, -⟩ := hK j v h ((⟨y.1, S.Uloc_lev v y.2⟩ : levelVL σ J v S.Lb)⁻¹ * ⟨x, hx⟩)
        (by rw [map_mul, map_inv, e1, inv_mul_cancel])
      have h2 := ((S.U_eq _).1 h1).2 v
      rw [emb_self] at h2
      have h3 := (S.Uloc v).mul_mem y.2 h2
      rwa [show y.1 * ((⟨y.1, S.Uloc_lev v y.2⟩ : levelVL σ J v S.Lb)⁻¹ * ⟨x, hx⟩).1 = x from mul_inv_cancel_left _ _] at h3
  · simp only [hlam, Units.val_inv_eq_inv_val, inv_inv]
    rw [Fin.prod_univ_two, hchi x, Units.coe_prod]
    have := finprod_mem_union (f := fun v => ((S.chi (embU S v (cmp S v x)) : ℂˣ) : ℂ)) hdis (hfin 0) (hfin 1)
    rw [finprod_mem_eq_finite_toFinset_prod _ ((hfin 0).union (hfin 1))] at this
    exact this
  · rw [hchi x, Units.coe_prod, norm_prod]
    refine Finset.prod_eq_one fun v hv => ?_
    have hj : ∃ j, (gp j : 𝓞 F) ∈ v.asIdeal := by
      rcases ((hfin 0).union (hfin 1)).mem_toFinset.1 hv with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    obtain ⟨j, h⟩ := hj
    haveI : Finite (kv F v) := glint_finite_residueField v
    have h1 : IsOfFinOrder (lam j v h ((r j v h).rangeRestrict (cmp S v x))) := (lam j v h).isOfFinOrder (isOfFinOrder_of_finite _)
    rw [hlam, isOfFinOrder_inv_iff] at h1
    exact ((Units.coeHom ℂ).isOfFinOrder h1).norm_eq_one
end GlobalTheory.Mem.Col2.ChartLevel
