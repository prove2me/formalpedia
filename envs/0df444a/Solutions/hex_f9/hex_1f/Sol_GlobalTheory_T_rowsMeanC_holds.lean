-- Prove2me | solution 1 for GlobalTheory.T.rowsMeanC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:53.366992+00:00
-- url     : https://prove2.me/submissions/4ef9db53-d9e3-4b19-966a-ca4a6ccbaa12

import Mathlib
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMean
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_d7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMeanStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_42.hex_47.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_one
import Theorems.hex_2f.hex_c7.Thm_Formalism_HermitianLatticesTheory_genusBasic_hS
import Theorems.hex_96.hex_da.Thm_Formalism_HermitianLatticesTheory_genusBasic_hsmul_left
import Theorems.hex_3a.hex_20.Thm_Formalism_HermitianLatticesTheory_genusBasic_hsmul_right
import Theorems.hex_b1.hex_c2.Thm_Formalism_HermitianLatticesTheory_genusBasic_lg
import Theorems.hex_ed.hex_9e.Thm_Formalism_HermitianLatticesTheory_genusBasic_mem_one_mul
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_GenusSelfDual_exists_sub_mem_locOrder
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_one_add_smul
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_31.hex_05.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr_pi
import Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
import Theorems.hex_f9.hex_43.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_isLattice
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue
import Theorems.hex_51.hex_ec.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue_of_mid
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mid_mid
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_pair_mid
import Theorems.hex_38.hex_29.Thm_GlobalTheory_LoopC_RowGlue_Mid_mid_eq
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_LoopC_RowGlue_StarStable_inv
import Theorems.hex_5b.hex_13.Thm_GlobalTheory_LoopC_RowGlue_StarStable_mem_inv
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_LoopC_RowGlue_StarStable_pow
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_LoopC_RowGlue_ddS_ne_zero
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_LoopC_RowGlue_ddS_stable
import Theorems.hex_e0.hex_f5.Thm_GlobalTheory_LoopC_RowGlue_forall_sumS
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_33.hex_11.Thm_GlobalTheory_Mass_OrbFib_encard_orbits
import Theorems.hex_f5.hex_0f.Thm_GlobalTheory_Mass_OrbFib_mem_orbit_out
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_a0.hex_cd.Thm_GlobalTheory_Mass_RowMean_exists_eq_glue
import Theorems.hex_f6.hex_bc.Thm_GlobalTheory_Mass_RowMean_glue_spec
import Theorems.hex_47.hex_d4.Thm_GlobalTheory_Mass_RowMean_gmap_loc_dual
import Theorems.hex_1c.hex_37.Thm_GlobalTheory_Mass_RowMean_inv_card_stab
import Theorems.hex_ab.hex_d9.Thm_GlobalTheory_Mass_RowMean_mem_glue
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_Mass_RowMean_resZ_bijective
import Theorems.hex_59.hex_c1.Thm_GlobalTheory_Mass_SplitOver_cyc_iff
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_Mass_SplitOver_smul_mem_of_gen
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_Mass_StabSplit_latIn_smul
import Theorems.hex_e4.hex_18.Thm_GlobalTheory_Mass_Transp_genus_stable
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_Mass_UnimodLoc_exists_basis
import Theorems.hex_13.hex_d8.Thm_GlobalTheory_Mass_UnimodLoc_exists_factor
import Theorems.hex_8c.hex_43.Thm_GlobalTheory_Mass_UnimodLoc_form_eq
import Theorems.hex_52.hex_41.Thm_GlobalTheory_Mass_UnimodLoc_mem_dualAt
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Mass_UnimodLoc_mem_locR_iff
import Theorems.hex_b5.hex_1e.Thm_GlobalTheory_Mass_orbSum_eq_sum_reps
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_NormOneSplit_card_norm_classes
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_NormOneSplit_exists_forall_hom_eq
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_NormOneSplit_finite_hom
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_NormOneSplit_ker_isMaximal
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_NormOneSplit_mem_span_iff
import Theorems.hex_32.hex_82.Thm_GlobalTheory_Published_herm_col
import Theorems.hex_27.hex_53.Thm_GlobalTheory_RowsMean_genus_eq_iff
import Theorems.hex_47.hex_0d.Thm_GlobalTheory_RowsMean_inv_card_eq
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_RowsMean_mass_nonneg
import Theorems.hex_0d.hex_28.Thm_GlobalTheory_RowsMean_sum_le_of_classes
import Theorems.hex_e1.hex_1d.Thm_GlobalTheory_RowsOrb_Basic_exists_smul_mem_lat
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_RowsOrb_Basic_hT_span_left
import Theorems.hex_46.hex_14.Thm_GlobalTheory_RowsOrb_Basic_hT_span_right
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_RowsOrb_Basic_latSpan_le
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_RowsOrb_Basic_mem_XO
import Theorems.hex_a0.hex_e5.Thm_GlobalTheory_RowsOrb_Basic_mem_hdual_iff
import Theorems.hex_ef.hex_09.Thm_GlobalTheory_RowsOrb_Basic_mem_orth_iff
import Theorems.hex_94.hex_df.Thm_GlobalTheory_RowsOrb_Basic_pW_coe
import Theorems.hex_a9.hex_ae.Thm_GlobalTheory_RowsOrb_Basic_pr_Wb
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_RowsOrb_Basic_pr_X
import Theorems.hex_d6.hex_ad.Thm_GlobalTheory_RowsOrb_ModelIso_corr_apply
import Theorems.hex_fa.hex_12.Thm_GlobalTheory_RowsOrb_ModelIso_corr_mem
import Theorems.hex_fe.hex_63.Thm_GlobalTheory_RowsOrb_ModelIso_fixedFrameOfWord_castSucc_eq_hyperbolic
import Theorems.hex_18.hex_a1.Thm_GlobalTheory_RowsOrb_ModelIso_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_9e.hex_13.Thm_GlobalTheory_RowsOrb_ModelIso_fixedFrameOfWord_last_eq_anisotropic
import Theorems.hex_4a.hex_7d.Thm_GlobalTheory_RowsOrb_ModelIso_hT_f_e
import Theorems.hex_f1.hex_9c.Thm_GlobalTheory_RowsOrb_ModelIso_hT_span_left
import Theorems.hex_60.hex_7e.Thm_GlobalTheory_RowsOrb_ModelIso_hT_span_span
import Theorems.hex_b9.hex_30.Thm_GlobalTheory_RowsOrb_ModelIso_span_eq_zero
import Theorems.hex_a5.hex_94.Thm_GlobalTheory_RowsOrb_Parts_XS_eq
import Theorems.hex_3c.hex_35.Thm_GlobalTheory_RowsOrb_Parts_Xsp_eq
import Theorems.hex_e5.hex_69.Thm_GlobalTheory_RowsOrb_Parts_lmap_eq
import Theorems.hex_96.hex_e6.Thm_GlobalTheory_RowsOrb_Parts_lsS_le
import Theorems.hex_a0.hex_e4.Thm_GlobalTheory_RowsOrb_Parts_map_perp
import Theorems.hex_c0.hex_2f.Thm_GlobalTheory_RowsOrb_StabAct_orth_e
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_RowsOrb_StabAct_transport
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_RowsOrb_Uniq_P_apply
import Theorems.hex_c3.hex_3d.Thm_GlobalTheory_RowsOrb_Uniq_P_iso
import Theorems.hex_58.hex_d4.Thm_GlobalTheory_RowsOrb_Uniq_coord
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_RowsOrb_Uniq_dual_symm
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_RowsOrb_Uniq_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_hh
import Theorems.hex_ab.hex_59.Thm_GlobalTheory_RowsOrb_Uniq_orth_span
import Theorems.hex_4d.hex_8a.Thm_GlobalTheory_RowsOrb_cardE
import Theorems.hex_4b.hex_dc.Thm_GlobalTheory_RowsOrb_hU_apply
import Theorems.hex_da.hex_92.Thm_GlobalTheory_RowsOrb_hb_apply
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_RowsOrb_mem_Lmap
import Theorems.hex_5e.hex_84.Thm_GlobalTheory_RowsOrb_mem_Ub
import Theorems.hex_72.hex_05.Thm_GlobalTheory_RowsOrb_mem_Wb
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_RowsOrb_zb_coe
import Theorems.hex_d9.hex_54.Thm_GlobalTheory_RowsOrbCard_conj_iota
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_RowsOrbCard_conj_isom
import Theorems.hex_8c.hex_dd.Thm_GlobalTheory_RowsOrbCard_conj_unconj
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_RowsOrbCard_definiteInclusion_orthogonal_negativeVector
import Theorems.hex_80.hex_94.Thm_GlobalTheory_RowsOrbCard_fixedFrameOfWord_X
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_RowsOrbCard_iota_apply
import Theorems.hex_20.hex_01.Thm_GlobalTheory_RowsOrbCard_iota_h
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RowsOrbCard_unconj_conj
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_SelfDualGenus_cc_mem_semiLoc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_SelfDualGenus_herm_eq_dotProduct
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_38.hex_3f.Thm_GlobalTheory_StdDefinite_cmData_maximalRealSubfield
import Theorems.hex_7a.hex_1c.Thm_GlobalTheory_T_anisotropicOrthogonal_totallyPositiveDefinite
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_T_base_lattice_construction_holds
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_T_definiteQuotientLattice_eq_image_anisotropicPart
import Theorems.hex_bd.hex_16.Thm_GlobalTheory_T_isometry_transports_discriminantModule
import Theorems.hex_17.hex_45.Thm_GlobalTheory_T_isometry_transports_genus_orbitSum
import Theorems.hex_4b.hex_71.Thm_GlobalTheory_T_rows_eq_of_stabilizer_conjugate_lattices
import Theorems.hex_a1.hex_dd.Thm_GlobalTheory_T_unitaryHostFieldArithmeticConditions
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_TypeAsm_HostArith_dI_star
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_TypeAsm_HostArith_fDeg_eq
import Theorems.hex_42.hex_68.Thm_GlobalTheory_TypeAsm_HostArith_finrank_O
import Theorems.hex_bf.hex_df.Thm_GlobalTheory_TypeAsm_HostArith_finrank_eq
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_TypeAsm_HostArith_rank_VS
import Theorems.hex_32.hex_aa.Thm_GlobalTheory_TypeAsm_HostArith_two_le_gS
import Theorems.hex_0c.hex_bb.Thm_GlobalTheory_TypeAsm_HostArith_vInv_eq
import Theorems.hex_c7.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_X_le_perp
import Theorems.hex_3e.hex_c6.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_mem_Mof
import Theorems.hex_95.hex_e5.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_mk_eq_mk
import Theorems.hex_0a.hex_8e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_weight_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.HermitianLatticesTheory GlobalTheory.Mass
namespace GlobalTheory.RowsMean
section General
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem mass_le_orbMass (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) :
    ENNReal.ofReal (mass h L) ≤ orbMass (isom h) (genus h L) := by
  unfold mass
  split_ifs with hs
  swap
  · simp
  have hs' : Formalism.ThetaLiftIndependence.IsClassReps h L hs.choose := hs.choose_spec
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have hrel : ∀ M : Submodule (𝓞 K) V, MulAction.orbitRel (isom h) (Submodule (𝓞 K) V)
      (Quotient.out (Quotient.mk'' M : MulAction.orbitRel.Quotient (isom h) (Submodule (𝓞 K) V))) M :=
    fun M => Quotient.exact' (Quotient.out_eq' _)
  have hq : ∀ M ∈ hs.choose, Quotient.out (Quotient.mk'' M :
      MulAction.orbitRel.Quotient (isom h) (Submodule (𝓞 K) V)) ∈ genus h L := by
    intro M hM
    obtain ⟨g, hg⟩ := hrel M
    rw [← hg]
    exact GlobalTheory.Mass.Transp.genus_stable L g M (hs'.1 M hM)
  let qm : hs.choose → {q : MulAction.orbitRel.Quotient (isom h) (Submodule (𝓞 K) V) //
      Quotient.out q ∈ genus h L} := fun M => ⟨Quotient.mk'' M.1, hq M.1 M.2⟩
  have hinj : Function.Injective qm := by
    rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ e
    have e' : (Quotient.mk'' M₁ : MulAction.orbitRel.Quotient (isom h) (Submodule (𝓞 K) V)) =
        Quotient.mk'' M₂ := congrArg Subtype.val e
    obtain ⟨g, hg⟩ := Quotient.exact' e'
    have hM₁ : M₁ ∈ genus h L := hs'.1 M₁ h₁
    have u := (hs'.2 M₁ hM₁).unique ⟨h₁, 1, one_mem _, genusBasic_gmap_one _⟩ ⟨h₂, g.1, g.2, hg⟩
    exact Subtype.ext u
  unfold orbMass orbSum
  rw [← Finset.sum_attach]
  have hterm : ∀ M : hs.choose, ENNReal.ofReal (((Nat.card (Formalism.ThetaLiftIndependence.autL h M.1) : ℕ) : ℝ))⁻¹ =
      ((ENat.card (MulAction.stabilizer (isom h) (Quotient.out (qm M).1)) : ℕ∞) : ℝ≥0∞)⁻¹ * 1 := by
    intro M
    rw [mul_one]
    have e1 : ENat.card (MulAction.stabilizer (isom h) (Quotient.out (qm M).1)) =
        ENat.card (Formalism.ThetaLiftIndependence.autL h M.1) :=
      ENat.card_congr (((MulAction.stabilizerEquivStabilizerOfOrbitRel (hrel M.1)).toEquiv).trans
        (stabEquiv h M.1))
    haveI : Nonempty (Formalism.ThetaLiftIndependence.autL h M.1) := ⟨stabEquiv h M.1 1⟩
    rw [e1, inv_card_eq]
  simp_rw [hterm]
  exact (Finset.sum_image (s := hs.choose.attach) (g := qm)
    (f := fun q : {q : MulAction.orbitRel.Quotient (isom h) (Submodule (𝓞 K) V) // Quotient.out q ∈ genus h L} =>
      ((ENat.card (MulAction.stabilizer (isom h) (Quotient.out q.1)) : ℕ∞) : ℝ≥0∞)⁻¹ * 1)
    (fun a _ b _ e => hinj e)).symm.le.trans (ENNReal.sum_le_tsum _)
end General
end GlobalTheory.RowsMean
end
end
section
namespace GlobalTheory.Mass.RowMean
section Cyclic
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver GlobalTheory.NormOneSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem cyclic_of_genus (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
    {T : ℕ} (hT : T.Prime)
    (hsp : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2)
    (L : Submodule (𝓞 K) V) (hL : IsIntLat h L)
    (e : Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})))
    (M : Submodule (𝓞 K) V) (hM : M ∈ genus h L) :
    IsIntLat h M ∧ ∃ x ∈ dual h M, (∀ y ∈ dual h M, ∃ r : 𝓞 K, y - r • x ∈ M) ∧
      ∀ r : 𝓞 K, r • x ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)} := by
  classical
  haveI := Fact.mk hT
  haveI := finite_hom (E := K) hT
  letI := Fintype.ofFinite (𝓞 K →+* ZMod T)
  obtain ⟨hMi, hd⟩ := (DiscOrder.main K V h hK hs hn L hL).2.2.2.1 M hM
  refine ⟨hMi, ?_⟩
  obtain ⟨x₀, hx₀, g1, g2⟩ := (cyc_iff _ _ _).1 e
  have sm : ∀ (g : V ≃ₗ[K] V) (r : 𝓞 K) (v : V), g (r • v) = r • g v := fun g r v =>
    (g.toLinearMap.restrictScalars (𝓞 K)).map_smul r v
  have kill : ∀ r ∈ Ideal.span {(T : 𝓞 K)}, ∀ y ∈ dual h M, r • y ∈ M := by
    intro r hr y hy
    refine genusBasic_lg (K := K) M _ fun P hP => ?_
    obtain ⟨g, hg, hgL⟩ := hM.2 P hP
    have h1 : y ∈ loc (K := K) P (dual h M) := locBasic_le_locS _ _ hy
    rw [← gmap_loc_dual h hs L M hL.1 hM.1 P hP.isPrime g hg hgL] at h1
    obtain ⟨w, ⟨s, hs', hw⟩, rfl⟩ := h1
    rw [← hgL]
    refine ⟨r • w, ⟨s, hs', ?_⟩, sm g r w⟩
    rw [smul_comm]
    exact smul_mem_of_gen g1 g2 hr hw
  have ex : ∀ ψ : 𝓞 K →+* ZMod T, ∃ x ∈ dual h M, ∀ r : 𝓞 K, r • x ∈ M → ψ r = 0 := by
    intro ψ
    have hP := ker_isMaximal ψ
    obtain ⟨g, hg, hgL⟩ := hM.2 _ hP
    have h1 : g x₀ ∈ gmap g (loc (K := K) (RingHom.ker ψ) (dual h L)) :=
      ⟨x₀, locBasic_le_locS _ _ hx₀, rfl⟩
    rw [gmap_loc_dual h hs L M hL.1 hM.1 _ hP.isPrime g hg hgL] at h1
    obtain ⟨s, hs', hw⟩ := h1
    refine ⟨_, hw, fun r hr => ?_⟩
    have h2 : r • s • g x₀ ∈ loc (K := K) (RingHom.ker ψ) M := locBasic_le_locS _ _ hr
    rw [← hgL] at h2
    obtain ⟨w, ⟨t, ht, hw'⟩, e2⟩ := h2
    have e3 : w = r • s • x₀ := g.injective (by rw [sm, sm]; exact e2)
    rw [e3, ← mul_smul, ← mul_smul, g2, mem_span_iff hT hsp] at hw'
    have h4 := hw' ψ
    rw [map_mul, map_mul] at h4
    have s0 : ψ s ≠ 0 := genusBasic_hS (K := K) _ hP s hs'
    have t0 : ψ t ≠ 0 := genusBasic_hS (K := K) _ hP t ht
    simpa [s0, t0] using h4
  choose xs hxs hann using ex
  choose es hes using fun ψ : 𝓞 K →+* ZMod T =>
    exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => if χ = ψ then 1 else 0)
  have hx : ∑ ψ, es ψ • xs ψ ∈ dual h M :=
    Submodule.sum_mem _ fun ψ _ => Submodule.smul_mem _ _ (hxs ψ)
  have ann : ∀ r : 𝓞 K, r • ∑ ψ, es ψ • xs ψ ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)} := by
    refine fun r => ⟨fun hr => (mem_span_iff hT hsp r).2 fun ψ => ?_, fun hr => kill r hr _ hx⟩
    have h1 := M.smul_mem (es ψ) hr
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ψ), smul_add, smul_add] at h1
    have h2 : es ψ • r • ∑ χ ∈ Finset.univ.erase ψ, es χ • xs χ ∈ M := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun χ hχ => ?_
      rw [← mul_smul, ← mul_smul]
      refine kill _ ((mem_span_iff hT hsp _).2 fun ρ => ?_) _ (hxs χ)
      rw [map_mul, map_mul, hes, hes]
      by_cases h3 : ρ = χ
      · rw [if_neg (h3 ▸ Finset.ne_of_mem_erase hχ), zero_mul, zero_mul]
      · rw [if_neg h3, mul_zero]
    have h3 := (Submodule.add_mem_iff_left _ h2).1 h1
    rw [← mul_smul, ← mul_smul] at h3
    have h4 := hann ψ _ h3
    simpa [hes] using h4
  refine ⟨_, hx, ?_, ann⟩
  set x := ∑ ψ, es ψ • xs ψ
  let f : 𝓞 K →ₗ[𝓞 K] (↥(dual h M) ⧸ M.comap (dual h M).subtype) :=
    (M.comap (dual h M).subtype).mkQ ∘ₗ LinearMap.toSpanSingleton (𝓞 K) (dual h M) ⟨x, hx⟩
  have hk : Ideal.span {(T : 𝓞 K)} = LinearMap.ker f := by
    ext r
    rw [← ann, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero (M.comap (dual h M).subtype)
      (x := r • (⟨x, hx⟩ : dual h M))).symm
  let f' := Submodule.liftQ (Ideal.span {(T : 𝓞 K)}) f hk.le
  have inj : Function.Injective f' :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hk.ge)
  have hc : Nat.card (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}) =
      Nat.card (↥(dual h M) ⧸ M.comap (dual h M).subtype) := by
    obtain ⟨e⟩ := e
    rw [← Nat.card_congr e.toEquiv]
    exact hd.symm
  haveI : Finite (↥(dual h M) ⧸ M.comap (dual h M).subtype) :=
    Nat.finite_of_card_ne_zero (DiscOrder.main K V h hK hs hn M hMi).1
  have sur := ((Nat.bijective_iff_injective_and_card f').2 ⟨inj, hc⟩).2
  intro y hy
  obtain ⟨a, ha⟩ := sur (Submodule.Quotient.mk ⟨y, hy⟩)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨r, (Submodule.Quotient.eq (M.comap (dual h M).subtype) (x := ⟨y, hy⟩)
    (y := r • (⟨x, hx⟩ : dual h M))).1 ha.symm⟩
end Cyclic
end GlobalTheory.Mass.RowMean
end
section
namespace GlobalTheory.Mass.RowMean
section Cyclic
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver GlobalTheory.NormOneSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem card_classes (hK : IsCMUnram K) {T : ℕ} (hT : T.Prime)
    (hsp : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2)
    (c : 𝓞 K) (hc : cj c = c)
    (hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)}) :
    Nat.card {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} // ∃ b : 𝓞 K, Ideal.Quotient.mk _ b = a ∧
      b * cj b - c ∈ Ideal.span {(T : 𝓞 K)}} = (T - 1) ^ fDeg K := by
  classical
  haveI := Fact.mk hT
  haveI := finite_hom (E := K) hT
  have hcm := GlobalTheory.StdDefinite.cmData_maximalRealSubfield hK
  have hcop : IsCoprime c (T : 𝓞 K) := by
    have h0 : ∀ ψ : 𝓞 K →+* ZMod T, ψ c ≠ 0 := by
      intro ψ hψ
      obtain ⟨u, hu⟩ := exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => if χ = ψ then 1 else 0)
      have := (mem_span_iff hT hsp _).1 (hc' u ((mem_span_iff hT hsp _).2 fun χ => ?_)) ψ
      · simp [hu] at this
      · rw [map_mul, hu]
        by_cases h1 : χ = ψ
        · rw [h1, hψ, mul_zero]
        · rw [if_neg h1, zero_mul]
    obtain ⟨u, hu⟩ := exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => (χ c)⁻¹)
    have : 1 - u * c ∈ Ideal.span {(T : 𝓞 K)} := (mem_span_iff hT hsp _).2 fun χ => by
      rw [map_sub, map_mul, hu, inv_mul_cancel₀ (h0 χ), map_one, sub_self]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨u, v, by rw [hv]; ring⟩
  have sp : ∀ r : 𝓞 K, ((cj r : 𝓞 K) : K) = star (r : K) := fun r =>
    locBasic_sigma_spec genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range r
  have key := card_norm_classes _ K hcm T hT hsp c (by rw [← sp, hc]) hcop
  have hf : Module.finrank ℚ (maximalRealSubfield K) = fDeg K := by
    haveI := hK.1
    have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
    have h2 := IsTotallyComplex.finrank K
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero] at h3
    rw [hcm.deg2] at h1
    unfold fDeg
    omega
  rw [← hf, ← key]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ⟨?_, ?_⟩)
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, cj b, h1, sp b, h2⟩
  · rintro ⟨b, y, h1, h2, h3⟩
    refine ⟨b, h1, ?_⟩
    rwa [show cj b = y from RingOfIntegers.ext ((sp b).trans h2.symm)]
end Cyclic
end GlobalTheory.Mass.RowMean
end
section
namespace GlobalTheory.Mass.RowMean
section Glue
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
variable {M : Submodule (𝓞 K) U} (hM : IsIntLat (hRes h U) M) {x : U} (hx : x ∈ dual (hRes h U) M)
  (g1 : ∀ y ∈ dual (hRes h U) M, ∃ r : 𝓞 K, y - r • x ∈ M)
  (g2 : ∀ r : 𝓞 K, r • x ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)})
  {c : 𝓞 K} (hc : algebraMap (𝓞 K) K c = T * hRes h U x x)
  (hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)})
include hs hT hz hU hM hx g1 g2
theorem fibre_card (hK : IsCMUnram K) (hn : (hRes h U).Nondegenerate)
    (hsp : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) :
    {L : Submodule (𝓞 K) V | Submodule.IsLattice K L ∧ IsUnimodular h L ∧
      (∀ t : K, t • z ∈ L ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ latIn U L = M}.encard =
      (((T - 1) ^ fDeg K : ℕ) : ℕ∞) := by
  have T0 : (T : K) ≠ 0 := Nat.cast_ne_zero.2 hT.ne_zero
  have hsU : (hRes h U).IsSymm := ⟨fun a b => hs.eq (a : V) (b : V)⟩
  have sp : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) = algebraMap (𝓞 K) K (cj r) := fun r =>
    (locBasic_sigma_spec genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range r).symm
  have hx' := (dualBasic_mem_dual _ M x).1 hx
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hx' _ ((g2 _).2 (Ideal.mem_span_singleton_self _)))
  rw [genusBasic_hsmul_left genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range, map_natCast, map_natCast] at hc
  have hcc : cj c = c := genusCovol_hinj (K := K) (by
    rw [← sp, hc, star_mul', star_natCast]
    congr 1
    exact hsU.eq x x)
  have hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)} := by
    intro r hr
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 hr
    have hk' := congrArg (algebraMap (𝓞 K) K) hk
    rw [map_mul, map_mul, map_natCast, hc] at hk'
    have e : algebraMap (𝓞 K) K r * hRes h U x x = algebraMap (𝓞 K) K k :=
      mul_left_cancel₀ T0 (by linear_combination -hk')
    rw [← g2, ← (dualLattice (𝓞 K) K U _ hsU hn star_algebraMap_ringOfIntegers_mem_range M hM.1).2.1, dualBasic_mem_dual]
    intro y hy
    obtain ⟨a, ha⟩ := g1 y hy
    rw [← sub_add_cancel y (a • x), map_add, LinearMap.add_apply]
    refine Submodule.add_mem _ ?_ ?_
    · rw [genusBasic_hsmul_right]
      exact genusBasic_mem_one_mul _ (hx' _ ha) _
    · rw [genusBasic_hsmul_left genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range, genusBasic_hsmul_right, e]
      exact genusBasic_mem_one_mul _ (Submodule.mem_one.2 ⟨k, rfl⟩) _
  have key := card_classes hK hT hsp c hcc hc'
  have hb : ∀ a : {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} // ∃ b : 𝓞 K, Ideal.Quotient.mk _ b = a ∧
      b * cj b - c ∈ Ideal.span {(T : 𝓞 K)}}, ∃ b : 𝓞 K, Ideal.Quotient.mk _ b = a.1 ∧
      b * cj b - c ∈ Ideal.span {(T : 𝓞 K)} := fun a => a.2
  choose β hβ1 hβ2 using hb
  have eqv : ∀ b b' : 𝓞 K, b * cj b - c ∈ Ideal.span {(T : 𝓞 K)} →
      (glue U M x z (algebraMap (𝓞 K) K b' / T) ≤ glue U M x z (algebraMap (𝓞 K) K b / T) ↔
        b' - b ∈ Ideal.span {(T : 𝓞 K)}) := by
    intro b b' hb
    have mv : ∀ t : K, (x : V) + t • z ∈ glue U M x z t := fun t =>
      (mem_glue U M x z t _).2 ⟨0, M.zero_mem, 1, 0, by simp⟩
    constructor
    · intro hle
      have := Submodule.sub_mem _ (hle (mv _)) (mv _)
      rw [add_sub_add_left_eq_sub, ← sub_smul,
        (glue_spec h hs hT hz hU hM hx g1 g2 hc hc' b hb).2.2.1] at this
      obtain ⟨p, hp⟩ := Submodule.mem_one.1 this
      refine Ideal.mem_span_singleton'.2 ⟨p, genusCovol_hinj (K := K) ?_⟩
      rw [map_mul, hp, map_sub, map_natCast]
      field_simp
    · intro hq w hw
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hq
      obtain ⟨m, hm, r, s, rfl⟩ := (mem_glue U M x z _ _).1 hw
      refine (mem_glue U M x z _ _).2 ⟨m, hm, r, s + r * q, ?_⟩
      congr 2
      have := congrArg (algebraMap (𝓞 K) K) hq
      simp only [map_sub, map_mul, map_natCast] at this
      simp only [map_add, map_mul]
      field_simp
      linear_combination (-algebraMap (𝓞 K) K r) * this
  haveI : Finite (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
    simpa [Ideal.span_singleton_eq_bot] using hT.ne_zero)
  rw [← key, ← ENat.card_eq_coe_natCard]
  refine (ENat.card_congr (Equiv.ofBijective (fun a => ⟨glue U M x z (algebraMap (𝓞 K) K (β a) / T),
    glue_spec h hs hT hz hU hM hx g1 g2 hc hc' _ (hβ2 a)⟩) ⟨fun a a' e => ?_, ?_⟩)).symm
  · apply Subtype.ext
    rw [← hβ1 a, ← hβ1 a', Ideal.Quotient.eq]
    exact (eqv _ _ (hβ2 a')).1 (congrArg Subtype.val e).le
  · rintro ⟨L, h1, h2, h3, h4⟩
    obtain ⟨b, hb, rfl⟩ := exists_eq_glue h hs hT hz hU hM hx g1 g2 hc hc' hn L h1 h2 h3 h4
    refine ⟨⟨Ideal.Quotient.mk _ b, b, rfl, hb⟩, Subtype.ext (le_antisymm ?_ ?_)⟩
    · exact (eqv _ _ hb).2 (Ideal.Quotient.eq.1 (hβ1 _))
    · exact (eqv _ _ (hβ2 _)).2 (Ideal.Quotient.eq.1 (hβ1 ⟨_, b, rfl, hb⟩).symm)
end Glue
end GlobalTheory.Mass.RowMean
end
section
namespace GlobalTheory.Mass.RowMean
section Orbits
open GlobalTheory.Mass GlobalTheory.Mass.OrbFib
open scoped ENNReal Classical
variable {G α β : Type} [Group G] [MulAction G α] [MulAction G β]
theorem orbSum_fibre (X : Set α) (Y : Set β) (π : α → β) (hπ : ∀ (g : G) x, π (g • x) = g • π x)
    (hX : Stable G X) (hY : Stable G Y) (hXY : Set.MapsTo π X Y) (n : ℕ)
    (hn : ∀ y ∈ Y, (X ∩ π ⁻¹' {y}).encard = n) (φ : β → ℝ≥0∞) (hφ : ∀ (g : G) y, φ (g • y) = φ y) :
    orbSum G X (fun x => φ (π x)) = (n : ℝ≥0∞) * orbSum G Y φ := by
  have e : (n : ℝ≥0∞) * orbSum G Y φ =
      orbSum G Y (fun y => (((X ∩ π ⁻¹' {y}).encard : ℕ∞) : ℝ≥0∞) * φ y) := by
    unfold orbSum
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    beta_reduce
    rw [hn _ q.2, ENat.toENNReal_coe, mul_left_comm]
  rw [e]
  unfold orbSum
  simp only [encard_orbits X hX, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun q => ?_
  obtain ⟨q, hq⟩ := q
  set x := Quotient.out q with hx
  let r : MulAction.orbitRel.Quotient G β := Quotient.mk (MulAction.orbitRel G β) (π x)
  obtain ⟨g, hg⟩ := (mem_orbit_out r (π x)).2 rfl
  have hr : Quotient.out r = g⁻¹ • π x := by
    rw [← hg]; simp
  have hrY : Quotient.out r ∈ Y := hr ▸ hY _ _ (hXY hq)
  rw [tsum_eq_single (⟨r, hrY⟩ : {q : MulAction.orbitRel.Quotient G β // Quotient.out q ∈ Y})]
  · simp only [hr]
    rw [hφ, ← mul_assoc, ← inv_card_stab π hπ x g⁻¹]
    refine ne_top_of_le_ne_top (b := (X ∩ π ⁻¹' {g⁻¹ • π x}).encard) ?_
      (Set.encard_le_encard (Set.inter_subset_inter_left _ ?_))
    · rw [hn _ (hr ▸ hrY)]
      exact ENat.coe_ne_top n
    · rintro _ ⟨u, rfl⟩
      exact hX u _ hq
  · intro s hs
    have : MulAction.orbit G x ∩ π ⁻¹' {Quotient.out s.1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => hs (Subtype.ext ?_)
      obtain ⟨⟨u, rfl⟩, h2⟩ := hz
      have h3 : π (u • x) = Quotient.out s.1 := h2
      refine ((mem_orbit_out s.1 (π x)).1 ⟨u⁻¹, ?_⟩).symm
      simp [← h3, hπ]
    rw [this]; simp
end Orbits
end GlobalTheory.Mass.RowMean
end
section
namespace GlobalTheory.Mass.RowMean
section Orbits
open GlobalTheory.Mass GlobalTheory.Mass.OrbFib
open scoped ENNReal Classical
variable {G α β : Type} [Group G] [MulAction G α] [MulAction G β]
theorem orbSum_fibre_equiv {G G' α β : Type} [Group G] [Group G'] [MulAction G α] [MulAction G' β]
    (e : G ≃* G') (X : Set α) (Y : Set β) (π : α → β) (hπ : ∀ (g : G) x, π (g • x) = e g • π x)
    (hX : Stable G X) (hY : Stable G' Y) (hXY : Set.MapsTo π X Y) (n : ℕ)
    (hn : ∀ y ∈ Y, (X ∩ π ⁻¹' {y}).encard = n) (φ : β → ℝ≥0∞) (hφ : ∀ (g : G') y, φ (g • y) = φ y) :
    orbSum G X (fun x => φ (π x)) = (n : ℝ≥0∞) * orbSum G' Y φ := by
  letI : MulAction G β := MulAction.compHom β e.toMonoidHom
  have hY' : Stable G Y := fun g y hy => hY (e g) y hy
  rw [orbSum_fibre X Y π hπ hX hY' hXY n hn φ fun g y => hφ (e g) y]
  congr 1
  exact OrbTransport.main G G' β β e id Y Y φ hY' hY (Set.bijOn_id Y) (fun _ _ _ => rfl) hφ
end Orbits
end GlobalTheory.Mass.RowMean
end
section
namespace GlobalTheory.Mass.RowMean
section Stabiliser
open GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.StabSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
include hU
end Stabiliser
end GlobalTheory.Mass.RowMean
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.StabSplit
section
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
end
end GlobalTheory.Mass.StabSplit
end
section
namespace GlobalTheory.Mass.RowMean
section Main
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
theorem main : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), Formalism.HermitianLatticesTheory.IsCMUnram K → h.IsSymm → ∀ (T : ℕ) (z : V) (U : Submodule K V), T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → h z z = -(T : K) → U = GlobalTheory.Mass.perp h (Submodule.span K {z}) → GlobalTheory.Mass.PD (GlobalTheory.Mass.hRes h U) → ∀ L₀ : Submodule (𝓞 K) U, GlobalTheory.Mass.IsIntLat (GlobalTheory.Mass.hRes h U) L₀ → Nonempty ((↥(Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀) ⧸ L₀.comap (Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → ∀ φ : Submodule (𝓞 K) U → ℝ≥0∞, (∀ (s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (M : Submodule (𝓞 K) U), φ (s • M) = φ M) → GlobalTheory.Mass.orbSum (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom h) z) {L : Submodule (𝓞 K) V | Submodule.IsLattice K L ∧ Formalism.HermitianLatticesTheory.IsUnimodular h L ∧ (∀ t : K, t • z ∈ L ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ GlobalTheory.Mass.latIn U L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀} (fun L => φ (GlobalTheory.Mass.latIn U L)) = ((T - 1 : ℕ) : ℝ≥0∞) ^ Formalism.HermitianLatticesTheory.fDeg K * GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀) φ := by
  intro K V _ _ _ _ _ _ _ _ h hK hs T z U hT hsp hz hU' hp L₀ hL₀ e φ hφ
  have hU : ∀ v, v ∈ U ↔ h z v = 0 := by
    intro v
    rw [hU', StabSplit.mem_perp]
    refine ⟨fun H => H z (Submodule.mem_span_singleton_self z), fun H x hx => ?_⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, H, smul_zero]
  have hsU : (hRes h U).IsSymm := ⟨fun a b => hs.eq (a : V) (b : V)⟩
  have hn : (hRes h U).Nondegenerate := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    constructor <;>
    · intro x hx
      by_contra h0
      have := hp τ x h0
      rw [hx x] at this
      simp at this
  have hπ : ∀ (g : MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom h) z) (L : Submodule (𝓞 K) V),
      latIn U (g • L) = MulEquiv.ofBijective _ (resZ_bijective h hs hT hz hU) g • latIn U L :=
    fun g L => StabSplit.latIn_smul h U g.1 (smul_compl h hU g) L
  have hY := Transp.genus_stable (h := hRes h U) L₀
  rw [← Nat.cast_pow]
  refine orbSum_fibre_equiv (MulEquiv.ofBijective _ (resZ_bijective h hs hT hz hU)) _ _ (latIn U) hπ ?_ hY
    (fun L hL => hL.2.2.2) _ (fun M hM => ?_) φ hφ
  · rintro g L ⟨h1, h2, h3, h4⟩
    have H := Formalism.HermitianLatticesTheory.isomAct (𝓞 K) K V h g.1.1 g.1.2 L
    refine ⟨H.2.2.2.2.2 h1, H.2.2.2.1.2 h2, fun t => ?_, hπ g L ▸ hY _ _ h4⟩
    have hg : g.1.1 z = z := g.2
    rw [← h3]
    constructor
    · rintro ⟨w, hw, e'⟩
      have : w = t • z := g.1.1.injective (by rw [map_smul, hg]; exact e')
      exact this ▸ hw
    · intro hw
      exact ⟨t • z, hw, by change g.1.1 (t • z) = _; rw [map_smul, hg]⟩
  · obtain ⟨hMi, x, hx, g1, g2⟩ := cyclic_of_genus _ hK hsU hn hT hsp L₀ hL₀ e M hM
    rw [← fibre_card h hs hT hz hU hMi hx g1 g2 hK hn hsp]
    congr 1
    ext L
    constructor
    · rintro ⟨⟨h1, h2, h3, -⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3, h4 ▸ hM⟩, h4⟩
end Main
end GlobalTheory.Mass.RowMean
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.RowsOrb.ModelIso
theorem GlobalTheory.RowsOrb.ub_equiv_model : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (W : Submodule D.host.E (VS D).V)
    (HW : Formalism.HermitianLatticeCounting.S6.HermSpace D.host.E W), GlobalTheory.DegAsm.IsEmb (GlobalTheory.TypeAsm.F0 X u) HW W.subtype →
    ∃ e : GlobalTheory.RowsOrb.Ub X u ≃ₗ[D.host.E] W, (∀ x y, HW.B.flip (e x) (e y) = GlobalTheory.RowsOrb.hU X u x y) ∧
      ∀ x : GlobalTheory.RowsOrb.Ub X u, ((e x : W) : (VS D).V) - ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) ∈ (GlobalTheory.TypeAsm.F0 X u).X := by
  intro D X u W HW hE

  have hWe : ∀ (w : W) a, (VS D).hT (X.eX a) (w : (VS D).V) = 0 := by
    intro w a
    have h := ((hE.2 (w : (VS D).V)).2 (Submodule.mem_sup_left ⟨w, rfl⟩)) a.castSucc
    change (VS D).hT (w : (VS D).V) ((GlobalTheory.TypeAsm.F0 X u).e a.castSucc) = 0 at h
    rw [fixedFrameOfWord_castSucc_eq_hyperbolic] at h
    exact p_symm_zero (VS D) h
  have hWz : ∀ w : W, (VS D).hT (X.zu u) (w : (VS D).V) = 0 := by
    intro w
    have h := ((hE.2 (w : (VS D).V)).2 (Submodule.mem_sup_left ⟨w, rfl⟩)) (Fin.last _)
    change (VS D).hT (w : (VS D).V) ((GlobalTheory.TypeAsm.F0 X u).e (Fin.last _)) = 0 at h
    rw [fixedFrameOfWord_last_eq_anisotropic] at h
    exact p_symm_zero (VS D) h
  have hXW : ∀ (w : W) {y : (VS D).V}, y ∈ Submodule.span D.host.E (Set.range X.eX) →
      (VS D).hT y (w : (VS D).V) = 0 ∧ (VS D).hT (w : (VS D).V) y = 0 := by
    intro w y hy
    have h := hT_span_left X (hWe w) hy
    exact ⟨h, p_symm_zero (VS D) h⟩
  have hBW : ∀ x y : W, HW.B x y = (VS D).hT (y : (VS D).V) (x : (VS D).V) := fun x y => (hE.1 x y).symm

  have hmWb : ∀ w : W, (w : (VS D).V) - corr X W w ∈ GlobalTheory.RowsOrb.Wb X := by
    intro w
    rw [GlobalTheory.RowsOrb.mem_Wb]
    intro b
    have hc := corr_mem X W w
    refine ⟨?_, ?_⟩
    · rw [map_sub, hWe w b, zero_sub, neg_eq_zero]
      exact p_symm_zero (VS D) (hT_span_left X (fun a => X.ee a b) hc)
    · rw [map_sub, corr_apply, map_sum]
      simp only [map_smul, hT_f_e, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, sub_self]
  have hmUb : ∀ w : W, (⟨(w : (VS D).V) - corr X W w, hmWb w⟩ : GlobalTheory.RowsOrb.Wb X) ∈ GlobalTheory.RowsOrb.Ub X u := by
    intro w
    rw [GlobalTheory.RowsOrb.mem_Ub]
    change (VS D).hT (X.zu u) ((w : (VS D).V) - corr X W w) = 0
    rw [map_sub, hWz w, zero_sub, neg_eq_zero]
    refine p_symm_zero (VS D) (hT_span_left X (fun a => (X.zu_orth u a).1) (corr_mem X W w))
  let g : W →ₗ[D.host.E] GlobalTheory.RowsOrb.Ub X u :=
    { toFun := fun w => ⟨⟨(w : (VS D).V) - corr X W w, hmWb w⟩, hmUb w⟩
      map_add' := fun x y => by ext; simp only [Submodule.coe_add, map_add]; abel
      map_smul' := fun c x => by ext; simp [smul_sub] }
  have hg : ∀ w, (((g w : GlobalTheory.RowsOrb.Wb X)) : (VS D).V) = (w : (VS D).V) - corr X W w := fun _ => rfl
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h0 : (w : (VS D).V) = corr X W w := by
      have := congrArg (fun x : GlobalTheory.RowsOrb.Ub X u => ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V)) hw
      simp only [hg, ZeroMemClass.coe_zero] at this
      exact sub_eq_zero.1 this
    have hmem : (w : (VS D).V) ∈ Submodule.span D.host.E (Set.range X.eX) := h0 ▸ corr_mem X W w
    exact HW.nondeg w fun y => by rw [hBW]; exact (hXW y hmem).2
  have hsurj : Function.Surjective g := by
    intro x
    have hv : ∀ a : Fin (D.R.rS + 1), (GlobalTheory.TypeAsm.HV D).B ((GlobalTheory.TypeAsm.F0 X u).e a) ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) = 0 := by
      intro a
      change (VS D).hT _ ((GlobalTheory.TypeAsm.F0 X u).e a) = 0
      refine Fin.lastCases ?_ (fun b => ?_) a
      · rw [fixedFrameOfWord_last_eq_anisotropic]; exact p_symm_zero (VS D) ((GlobalTheory.RowsOrb.mem_Ub X u _).1 x.2)
      · rw [fixedFrameOfWord_castSucc_eq_hyperbolic]; exact p_symm_zero (VS D) ((((x : GlobalTheory.RowsOrb.Wb X)).2 b).1)
    obtain ⟨y, ⟨w, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.1 ((hE.2 _).1 hv)
    refine ⟨w, ?_⟩
    rw [fixedFrameOfWord_isotropicSpan_eq] at hz
    have hd : ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) - ((g w : GlobalTheory.RowsOrb.Wb X) : (VS D).V) = 0 := by
      apply span_eq_zero X
      · rw [hg, ← hyz]
        have : (W.subtype w + z) - ((w : (VS D).V) - corr X W w) = z + corr X W w := by
          simp only [Submodule.subtype_apply]; abel
        rw [this]
        exact Submodule.add_mem _ hz (corr_mem X W w)
      · intro b
        exact ((Submodule.sub_mem _ (x : GlobalTheory.RowsOrb.Wb X).2 (g w : GlobalTheory.RowsOrb.Wb X).2) b).2
    ext
    exact (sub_eq_zero.1 hd).symm
  let e := (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).symm
  have hge : ∀ x, g (e x) = x := fun x => (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).apply_symm_apply x
  have hxe : ∀ x : GlobalTheory.RowsOrb.Ub X u, ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) = ((e x : W) : (VS D).V) - corr X W (e x) := by
    intro x
    rw [← hg (e x), hge x]
  refine ⟨e, fun x y => ?_, fun x => ?_⟩
  · rw [LinearMap.flip_apply, hBW, GlobalTheory.RowsOrb.hU_apply, hxe x, hxe y]
    have h1 := (hXW (e y) (corr_mem X W (e x))).1
    have h2 := (hXW (e x) (corr_mem X W (e y))).2
    have h3 := hT_span_span X (corr_mem X W (e x)) (corr_mem X W (e y))
    simp only [map_sub, LinearMap.sub_apply, h1, h2, h3, sub_zero]
  · rw [hxe x, sub_sub_cancel, fixedFrameOfWord_isotropicSpan_eq]
    exact corr_mem X W (e x)
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.anisotropicOrthogonal_isometric_definiteModel : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (W : Submodule D.host.E (VS D).V) (HW : Formalism.HermitianLatticeCounting.S6.HermSpace D.host.E W), GlobalTheory.DegAsm.IsEmb (GlobalTheory.TypeAsm.F0 X u) HW W.subtype → ∃ e : GlobalTheory.RowsOrb.Ub X u ≃ₗ[D.host.E] W, (∀ x y, HW.B.flip (e x) (e y) = GlobalTheory.RowsOrb.hU X u x y) ∧ ∀ x : GlobalTheory.RowsOrb.Ub X u, ((e x : W) : (VS D).V) - ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) ∈ (GlobalTheory.TypeAsm.F0 X u).X := by
  first | exact @GlobalTheory.RowsOrb.ub_equiv_model | exact GlobalTheory.RowsOrb.ub_equiv_model | (intros; apply GlobalTheory.RowsOrb.ub_equiv_model <;> assumption)
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem iota_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V) (w : Wb X) :
    iota X u w ∈ PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ ↔ w ∈ Lmap X u Λ := by
  rw [PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mem_Mof, mem_Lmap, fixedFrameOfWord_X]
  constructor
  · rintro ⟨a, haΛ, hmk⟩
    rw [iota_apply, PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mk_eq_mk] at hmk
    refine Submodule.mem_sup.2 ⟨a, haΛ, (w : (VS D).V) - a, ?_, by abel⟩
    have := Submodule.neg_mem _ hmk
    rw [neg_sub] at this
    exact this
  · intro hw
    obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hw
    have hxX : x ∈ (X.Fu u).X := hx
    have hlp : l ∈ perpS (VS D) (X.Fu u).X := by
      have : l = (w : (VS D).V) - x := by rw [← hlx]; abel
      rw [this]
      exact Submodule.sub_mem _ (Wb_le X u w) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.X_le_perp D (X.Fu u) hxX)
    refine ⟨⟨l, hlp⟩, hl, ?_⟩
    rw [iota_apply, PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mk_eq_mk]
    have : l - (w : (VS D).V) = -x := by rw [← hlx]; abel
    show l - (w : (VS D).V) ∈ _
    rw [this]
    exact Submodule.neg_mem _ hxX
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem gmap_conj (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : Wb X ≃ₗ[D.host.E] Wb X) :
    Formalism.HermitianLatticesTheory.gmap (conj X u g) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) =
              PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ ↔
      Formalism.HermitianLatticesTheory.gmap g (Lmap X u Λ) = Lmap X u Λ := by
  have key : ∀ w, iota X u w ∈ Formalism.HermitianLatticesTheory.gmap (conj X u g) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) ↔
      w ∈ Formalism.HermitianLatticesTheory.gmap g (Lmap X u Λ) := by
    intro w
    simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨(iota X u).symm y, (iota_mem X u Λ _).1 (by simpa using hy), ?_⟩
      apply (iota X u).injective
      rw [← h, ← conj_iota]
      simp
    · rintro ⟨y, hy, h⟩
      refine ⟨iota X u y, (iota_mem X u Λ y).2 hy, ?_⟩
      rw [conj_iota, h]
  constructor
  · intro h
    ext w
    rw [← key, h, iota_mem]
  · intro h
    ext q
    rw [← (iota X u).apply_symm_apply q, key, h, iota_mem]
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem conj_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : MulAction.stabilizer (Gz X u) (Lmap X u Λ)) :
    conj X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) ∈
      PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) := by
  have hz : (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u) = zb X u :=
    MulAction.mem_stabilizer_iff.1 (g : Gz X u).2
  have hL : Formalism.HermitianLatticesTheory.gmap (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (Lmap X u Λ) =
      Lmap X u Λ := MulAction.mem_stabilizer_iff.1 g.2
  have hg : ∀ x y, hb X ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) x)
      ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) y) = hb X x y :=
    ((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)).2
  refine ⟨⟨conj_isom X u _ hg, ?_⟩, (gmap_conj X u Λ _).2 hL⟩
  have e := conj_iota X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u)
  rw [hz, definiteInclusion_orthogonal_negativeVector] at e
  exact e
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem unconj_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (σ : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ)) :
    ∃ (h1 : unconj X u σ.1 ∈ Formalism.HermitianLatticesTheory.isom (hb X)) (h2 : (⟨unconj X u σ.1, h1⟩ : Formalism.HermitianLatticesTheory.isom (hb X)) ∈ Gz X u),
      (⟨⟨unconj X u σ.1, h1⟩, h2⟩ : Gz X u) ∈ MulAction.stabilizer (Gz X u) (Lmap X u Λ) := by
  obtain ⟨⟨hi, hz⟩, hM⟩ := σ.2
  have h1 : unconj X u σ.1 ∈ Formalism.HermitianLatticesTheory.isom (hb X) := by
    intro x y
    rw [← iota_h, ← iota_h]
    have e : ∀ w, iota X u (unconj X u σ.1 w) = σ.1 (iota X u w) := fun w => by simp [unconj]
    rw [e, e]
    exact hi _ _
  refine ⟨h1, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff]
    show unconj X u σ.1 (zb X u) = zb X u
    apply (iota X u).injective
    simp only [unconj, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, definiteInclusion_orthogonal_negativeVector]
    exact hz
  · rw [MulAction.mem_stabilizer_iff]
    show Formalism.HermitianLatticesTheory.gmap (unconj X u σ.1) (Lmap X u Λ) = Lmap X u Λ
    rw [← gmap_conj, conj_unconj]
    exact hM
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem card_stab (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Nat.card (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ)) =
      Nat.card (MulAction.stabilizer (Gz X u) (Lmap X u Λ)) := by
  refine (Nat.card_congr
    { toFun := fun g => ⟨conj X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X), conj_mem X u Λ g⟩
      invFun := fun σ => ⟨⟨⟨unconj X u σ.1, (unconj_mem X u Λ σ).1⟩, (unconj_mem X u Λ σ).2.1⟩,
        (unconj_mem X u Λ σ).2.2⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact unconj_conj X u _
      right_inv := fun σ => by
        apply Subtype.ext
        exact conj_unconj X u _ }).symm
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb
theorem card_autLz : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ →
    ∀ Λ ∈ Y.what₂ u, Nat.card (autLz D (X.Fu u) Λ) =
      Nat.card (MulAction.stabilizer (GlobalTheory.RowsOrb.Gz X u) (GlobalTheory.RowsOrb.Lmap X u Λ)) := by
  intro D large₂ X Y u _ Λ hΛ
  rw [PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.row_weight_formula D u (X.Fu u) Λ ((Y.rowsOK u).1 Λ hΛ)]
  exact GlobalTheory.RowsOrbCard.card_stab X u Λ
end GlobalTheory.RowsOrb
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.card_row_automorphisms_eq_lattice_stabilizer : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Nat.card (autLz D (X.Fu u) Λ) = Nat.card (MulAction.stabilizer (GlobalTheory.RowsOrb.Gz X u) (GlobalTheory.RowsOrb.Lmap X u Λ)) := by
  first | exact @GlobalTheory.RowsOrb.card_autLz | exact GlobalTheory.RowsOrb.card_autLz | (intros; apply GlobalTheory.RowsOrb.card_autLz <;> assumption)
end
section
open Matrix IsLocalRing
namespace GlobalTheory.UnramifiedHermitian
section Diagonal
variable {R : Type*} [CommRing R] (c : R →+* R) {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
end Diagonal
end GlobalTheory.UnramifiedHermitian
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Mat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
theorem exists_unitary [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    {A N A' N' : Matrix (Fin n) (Fin n) E} (hA : ∀ a b, cc (A a b) = A b a) (hA' : ∀ a b, cc (A' a b) = A' b a)
    (h1 : ∀ i j, A i j ∈ semiLoc v) (h2 : ∀ i j, N i j ∈ semiLoc v) (hAN : A * N = 1)
    (h1' : ∀ i j, A' i j ∈ semiLoc v) (h2' : ∀ i j, N' i j ∈ semiLoc v) (hAN' : A' * N' = 1)
    (T : GL (Fin n) E) (hT : A' = T.1ᵀ * A * T.1.map cc) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γᵀ * A * γ.map cc = A ∧ ∀ i j, ((T⁻¹).1 * γ) i j ∈ semiLoc v := by
  obtain ⟨P, hP, hPi, hPA⟩ := exists_factor v hA h1 h2 hAN
  obtain ⟨Q, hQ, hQi, hQA⟩ := exists_factor v hA' h1' h2' hAN'
  have hd : A.det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hAN).ne_zero
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ, 0 < p ∧ (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
    ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)), Ideal.absNorm_mem _⟩
  let T' : GL (Fin n) (LocAlg v) := Matrix.GeneralLinearGroup.map (locEmb v) T
  have hT' : T'.1ᵀ * A.map (locEmb v) * T'.1.map (locConj v) = Q.1ᵀ * 1 * Q.1.map (locConj v) := by
    rw [Matrix.mul_one, ← hQA, hT, Matrix.map_mul, Matrix.map_mul]
    rfl
  let u : GL (Fin n) (LocAlg v) := T' * Q⁻¹ * P
  have hu : u.1ᵀ * A.map (locEmb v) * u.1.map (locConj v) = A.map (locEmb v) := by
    have e : (T' * Q⁻¹).1ᵀ * A.map (locEmb v) * (T' * Q⁻¹).1.map (locConj v) = 1 := by
      rw [Units.val_mul, UnramifiedHermitian.congr_mul, hT', ← UnramifiedHermitian.congr_mul, Units.mul_inv]
      simp
    rw [Units.val_mul, UnramifiedHermitian.congr_mul, e, Matrix.mul_one, ← hPA]
  haveI : IsArtinianRing (LocAlg v) := IsArtinianRing.of_finite (v.adicCompletion (maximalRealSubfield E)) _
  obtain ⟨lam, hlam, hlu⟩ := (infinite_norm_one E).exists_notMem_finite
    (finite_not_isUnit_one_add_smul (locEmb v) u.1)
  obtain ⟨γ, hγ, hγX⟩ := exists_unitary_congr_pi (T := Unit) (A := fun _ => LocAlg v) (fun _ => locEmb v)
    (IsCMField.complexConj E : E →+* E) (fun _ => locConj v) (fun _ => locConj_locEmb v)
    (IsCMField.complexConj_apply_apply E) (fun _ => locConj_locConj v) A
    (Matrix.ext fun a b => hA b a) hd (fun _ => (locOrder v).toSubring) (fun _ z => locConj_mem v)
    (fun z => by
      obtain ⟨x, hx⟩ := exists_sub_mem_locOrder ({v} : Finset _)
        (fun w => (Finset.mem_singleton.1 w.2).symm ▸ z ())
      exact ⟨x, fun _ => hx ⟨v, Finset.mem_singleton_self v⟩⟩)
    (fun x => by
      obtain ⟨k, s, hk, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
        (Algebra.IsAlgebraic.isAlgebraic x)).exists_nsmul_eq (𝓞 E)
      exact ⟨k, Nat.pos_of_ne_zero hk, fun _ => by rw [← map_nsmul, hx]; exact locEmb_mem_locOrder v s⟩)
    p hp0 (fun _ => exists_inv_one_add v hp) (fun _ => u) (fun _ => T') (fun _ => hu) lam hlam
    (fun _ => not_not.1 hlu)
  refine ⟨γ, hγ, fun i j => (locEmb_mem_locOrder_iff v _).1 ?_⟩
  have h3 : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 ∈ (locOrder v).toSubring.matrix := hγX ()
  have h4 := mul_mem (mul_mem h3 hQi) hP
  have e : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 * (Q⁻¹).1 * P.1 = ((T⁻¹).1 * γ).map (locEmb v) := by
    have e1 : (u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1) = 1 := Units.inv_mul u
    have e2 : (T'⁻¹).1 = (T⁻¹).1.map (locEmb v) := rfl
    rw [Matrix.map_mul, ← e2]
    calc _ = (T'⁻¹).1 * γ.map (locEmb v) * ((u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_one]
  rw [e] at h4
  exact h4 i j
end Mat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [FiniteDimensional K V]
theorem gram (h : V →ₗ⋆[K] V →ₗ[K] K) (hn : h.Nondegenerate) {n : ℕ} (b : Module.Basis (Fin n) K V)
    (L : Submodule (𝓞 K) V) (hb : ∀ x, x ∈ loc (K := K) P L ↔ ∀ i, b.repr x i ∈ semiLoc v)
    (hu : IsUnimodularAt h P L) :
    (∀ i j, h (b j) (b i) ∈ semiLoc v) ∧ ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ semiLoc v) ∧
      (Matrix.of fun i j => h (b j) (b i)) * N = 1 := by
  have hm : ∀ x, x ∈ loc (K := K) P L ↔ ∀ y ∈ loc (K := K) P L, h y x ∈ semiLoc v := fun x => by
    conv_lhs => rw [← hu, mem_dualAt]
    simp only [mem_locR_iff hst v hP hPv]
  have hbi : ∀ i, b i ∈ loc (K := K) P L := fun i => (hb _).2 fun j => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨fun i j => (hm _).1 (hbi i) _ (hbi j), ?_⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => h (b j) (b i) with hA
  have hd : A.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (b.equivFun.symm.map_eq_zero_iff.1 (hn.2 _ fun y => ?_))
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, hc, zero_dotProduct]
  refine ⟨A⁻¹, fun i j => ?_, Matrix.mul_nonsing_inv _ hd.isUnit⟩
  have := (hb _).1 ((hm (b.equivFun.symm (Pi.single i 1 ᵥ* A⁻¹))).2 fun y hy => by
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hd.isUnit, Matrix.vecMul_one, single_dotProduct, one_mul]
    exact cc_mem_semiLoc v ((hb y).1 hy i)) j
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  simpa using this
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_isom [Algebra.Unramified (𝓞 (maximalRealSubfield K)) (𝓞 K)]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) (L L' : Submodule (𝓞 K) V)
    (hL : Submodule.IsLattice K L) (hL' : Submodule.IsLattice K L')
    (hu : IsUnimodularAt h P L) (hu' : IsUnimodularAt h P L') :
    ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  obtain ⟨b, hb⟩ := exists_basis hst v hP hPv L hL
  obtain ⟨b', hb'⟩ := exists_basis hst v hP hPv L' hL'
  obtain ⟨h1, N, h2, hN⟩ := gram hst v hP hPv h hn b L hb hu
  obtain ⟨h1', N', h2', hN'⟩ := gram hst v hP hPv h hn b' L' hb' hu'
  let T : GL (Fin (Module.finrank K V)) K :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩
  obtain ⟨γ, hγ, hγT⟩ := exists_unitary v (A := Matrix.of fun i j => h (b j) (b i))
    (A' := Matrix.of fun i j => h (b' j) (b' i)) (fun i j => (hst _).symm.trans (hs.eq _ _))
    (fun i j => (hst _).symm.trans (hs.eq _ _)) h1 h2 hN h1' h2' hN' T (by
      ext i j
      rw [← Published.herm_col, Matrix.of_apply, form_eq hst h b]
      rfl)
  have hγd : γ.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hγ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at this
    exact (Matrix.isUnit_det_of_right_inverse hN).ne_zero this.symm
  let g : V ≃ₗ[K] V := (b.equivFun.trans
    (Matrix.toLinearEquiv' γ (Matrix.invertibleOfIsUnitDet γ hγd.isUnit))).trans b.equivFun.symm
  have hg : ∀ x, b.equivFun (g x) = γ *ᵥ b.equivFun x := fun x => b.equivFun.apply_symm_apply _
  have hgi : ∀ x y, h (g x) (g y) = h x y := fun x y => by
    rw [form_eq hst h b, form_eq hst h b y x, hg, hg, herm_mulVec, hγ]
  have hle : ∀ x ∈ loc (K := K) P L, g x ∈ loc (K := K) P L' := fun x hx => (hb' _).2 fun i => by
    have e : b'.repr (g x) i = ((b'.toMatrix b * γ) *ᵥ b.equivFun x) i := by
      rw [← Matrix.mulVec_mulVec, ← hg]
      exact (congrFun (b.toMatrix_mulVec_repr b' (g x)) i).symm
    rw [e, Matrix.mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hγT i j) ((hb x).1 hx j)
  refine ⟨g, hgi, le_antisymm ?_ fun z hz => ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rw [← hu, SetLike.mem_coe, mem_dualAt]
    intro y hy
    rw [← hgi, g.apply_symm_apply]
    rw [← hu', mem_dualAt] at hz
    exact hz _ (hle y hy)
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
theorem exists_isom_of_isUnimodularAt : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (L L' : Submodule (𝓞 K) V), Submodule.IsLattice K L → Submodule.IsLattice K L' → ∀ P : Ideal (𝓞 K), P.IsMaximal → IsUnimodularAt h P L → IsUnimodularAt h P L' → ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  intro K V _ _ _ _ _ _ _ _ h hc hs hn L L' hL hL' P hP hu hu'
  obtain ⟨_, hst⟩ := (GlobalTheory.LeastExponentCompare.conj_iff K star).1 ⟨hc.2.1, by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 P hP
    refine ⟨algebraMap (𝓞 K) K θ, fun e => e2 ?_⟩
    rw [show t = θ from RingOfIntegers.ext (e1.trans e), sub_self]
    exact zero_mem _⟩
  have hst' : ∀ x : K, star x = cc x := congrFun hst
  haveI := Formalism.L2.Pj.unramBridge_holds K fun Q hQ => by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 Q hQ
    refine ⟨θ, ?_⟩
    have : RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K) θ = t :=
      RingOfIntegers.ext (e1.trans (hst' _)).symm
    rwa [this]
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩
  exact exists_isom hst' (w.under (𝓞 (maximalRealSubfield K))) hP.isPrime rfl h hs hn L L' hL hL' hu hu'
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem absNorm_dI_eq_abs_discr_of_discr_eq_sq (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = |(NumberField.discr D.host.E : ℝ)| := by
  have := D.host.toHostAx.isCMField_hostE
  unfold dI
  rw [Ideal.absNorm_algebraMap, GlobalTheory.TypeAsm.HostArith.finrank_O,
    NumberField.absNorm_differentIdeal D.host.F (𝓞 D.host.F), hd]
  push_cast
  rw [abs_pow, Nat.cast_natAbs, Int.cast_abs]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem absNorm_dI (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = (2 * D.host.v) ^ (2 * D.R.f) := by
  rw [absNorm_dI_eq_abs_discr_of_discr_eq_sq D hd]
  have h2 := GlobalTheory.TypeAsm.HostArith.finrank_eq D
  have hf : (0 : ℝ) < ((2 * D.R.f : ℕ) : ℝ) := by
    rw [← h2]; exact_mod_cast Module.finrank_pos
  have hv : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
  rw [hv]
  unfold Formalism.BasicNotions.Host.rdE
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
    inv_mul_cancel₀ hf.ne', Real.rpow_one]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem one_le_host_v : 1 ≤ D.host.v := by
  have h := D.host.toHostAx.der.rd_sq_ge
  have ho : (1 : ℝ) ≤ D.R.toFrame.ord := by exact_mod_cast D.R.toFrame.ord_pos
  have hrd : D.host.rdE = D.host.toHostRaw.rd := rfl
  have hnn : 0 ≤ D.host.rdE := by unfold Formalism.BasicNotions.Host.rdE; positivity
  rw [← hrd] at h
  unfold Formalism.BasicNotions.Host.v
  nlinarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem dI_ne_bot (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) : dI D ≠ ⊥ := by
  intro h
  have h1 := absNorm_dI D hd
  rw [h, Ideal.absNorm_bot, Nat.cast_zero] at h1
  have hv := one_le_host_v D
  have : (0 : ℝ) < (2 * D.host.v) ^ (2 * D.R.f) := pow_pos (by linarith) _
  linarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem places : GlobalTheory.DegVol.IsPlaces (embS D) := by
  have := D.host.toHostAx.isCMField_hostE
  have : IsGalois ℚ D.host.E := D.host.toHostAx.hostE_isGalois
  have hcc : ∀ g : D.R.GG, (D.R.toFrame.cc * g).1.2 = - g.1.2 := by
    intro g
    simp [Formalism.HC.Frame.cc, Formalism.FrobeniusOrbits.c0]
  have hemb : ∀ (τ : D.what₂.Tau) (x : D.host.E),
      embS D τ x = D.host.φ₀ (D.host.gal.symm (D.eTau τ : D.R.GG) x) := fun _ _ => rfl
  have hconj : ∀ y : D.host.E, D.host.φ₀ (D.host.conj y) = starRingEnd ℂ (D.host.φ₀ y) :=
    fun y => D.host.toHostAx.conjE_apply _ y
  refine ⟨fun τ a => D.sp.cm.cmUnram.2.1 _ a, fun w => ?_⟩

  have key : ∀ τ₁ τ₂ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ₁) =
      NumberField.InfinitePlace.mk (embS D τ₂) → τ₁ = τ₂ := by
    intro τ₁ τ₂ h
    rw [NumberField.InfinitePlace.mk_eq_iff] at h
    have h1 := (D.eTau τ₁).2
    have h2 := (D.eTau τ₂).2
    rw [Formalism.HC.Frame.mem_Psi_iff] at h1 h2
    apply D.eTau.injective
    apply Subtype.ext
    apply D.host.gal.symm.injective
    rcases h with h | h
    · ext x
      apply D.host.φ₀.injective
      have := DFunLike.congr_fun h x
      rwa [hemb, hemb] at this
    · exfalso
      have heq : D.host.conj * D.host.gal.symm (D.eTau τ₁ : D.R.GG) =
          D.host.gal.symm (D.eTau τ₂ : D.R.GG) := by
        ext x
        apply D.host.φ₀.injective
        have := DFunLike.congr_fun h x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq, hemb, hemb] at this
        rw [AlgEquiv.mul_apply, hconj]
        exact this
      have h3 := congrArg (fun g : D.R.GG => g.1.2) (congrArg D.host.gal heq)
      simp only [map_mul, MulEquiv.apply_symm_apply] at h3
      rw [show D.host.gal D.host.conj = D.R.toFrame.cc from D.host.gal.apply_symm_apply _,
        hcc, h1, h2] at h3
      exact absurd h3 (by decide)

  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    D.host.φ₀ w.embedding (Subsingleton.elim _ _)
  have hwρ : ∀ x, D.host.φ₀ (σ.symm x) = w.embedding x := fun x => by rw [← hσ]; rfl
  have hex : ∃ τ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ) = w := by
    by_cases hgP : D.host.gal σ.symm ∈ D.R.Psi
    · refine ⟨D.eTau.symm ⟨_, hgP⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hgP⟩) = w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply]
        simp only [MulEquiv.symm_apply_apply]
        exact hwρ x
      rw [this, NumberField.InfinitePlace.mk_embedding]
    · have hg' : D.R.toFrame.cc * D.host.gal σ.symm ∈ D.R.Psi := by
        rw [Formalism.HC.Frame.mem_Psi_iff] at hgP ⊢
        rw [hcc]
        rcases Int.units_eq_one_or (D.host.gal σ.symm).1.2 with h | h
        · exact absurd h hgP
        · rw [h, neg_neg]
      refine ⟨D.eTau.symm ⟨_, hg'⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hg'⟩) = NumberField.ComplexEmbedding.conjugate w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
        simp only [map_mul, MulEquiv.symm_apply_apply, AlgEquiv.mul_apply]
        rw [show D.host.gal.symm D.R.toFrame.cc = D.host.conj from rfl, hconj, hwρ]
      rw [this, NumberField.InfinitePlace.mk_conjugate_eq, NumberField.InfinitePlace.mk_embedding]
  obtain ⟨τ, hτ⟩ := hex
  exact ⟨τ, hτ, fun τ' hτ' => key τ' τ (hτ'.trans hτ.symm)⟩
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem card_Tau_eq_f : Fintype.card D.what₂.Tau = D.R.f := by
  have hP := (HostArith.places D).2
  have hb : Function.Bijective (fun τ => NumberField.InfinitePlace.mk (embS D τ)) :=
    ⟨fun a b h => (hP _).unique h rfl, fun w => (hP w).exists⟩
  rw [Fintype.card_of_bijective hb]
  exact HostArith.fDeg_eq D
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem hostC : HostC := by
  intro D large₂ hStd
  obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hK⟩ := hStd
  obtain ⟨⟨-, hD0, -⟩, -⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, hsplit, -⟩ := hD0
  have hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2 := D.host.toHostAx.der.discr_sq
  exact ⟨D.sp.cm.cmUnram, HostArith.places D, HostArith.vInv_eq D, HostArith.one_le_host_v D,
    HostArith.fDeg_eq D, HostArith.card_Tau_eq_f D, HostArith.finrank_eq D, HostArith.dI_ne_bot D hd,
    HostArith.dI_star D, HostArith.absNorm_dI D hd, HostArith.rank_VS D, HostArith.two_le_gS D,
    fun u => ⟨(D.mem u).A.T_prime, (hsplit u).1⟩⟩
end GlobalTheory.TypeAsm
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.ExGenus
theorem mem_genus_of_isUnimodular : ∀ (D : D7) (large₂ : SizeData₂ D), GlobalTheory.TypeAsm.Std D large₂ → ∀ (X : HidaSetting D) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V), Submodule.IsLattice D.host.E Λ → Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ → Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0 := by
  intro D large₂ hS _ _ Λ hΛ hU
  have hCM : Formalism.HermitianLatticesTheory.IsCMUnram D.host.E := (GlobalTheory.TypeAsm.hostC D large₂ hS).1

  have hloc : ∀ L : Submodule (𝓞 D.host.E) (VS D).V, Submodule.IsLattice D.host.E L →
      (Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT L ↔
        ∀ P : Ideal (𝓞 D.host.E), P.IsMaximal → Formalism.HermitianLatticesTheory.IsUnimodularAt (VS D).hT P L) :=
    fun L hL => (Formalism.HermitianLatticesTheory.locDual (𝓞 D.host.E) D.host.E (VS D).V (VS D).hT (VS D).herm
      Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range L hL.fg).2
  refine ⟨hΛ, fun P hP => ?_⟩

  exact GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt D.host.E (VS D).V (VS D).hT hCM (VS D).herm
    (VS D).nondeg (VS D).L0 Λ (VS D).standardTuple_isLattice hΛ P hP
    ((hloc _ (VS D).standardTuple_isLattice).1 (VS D).baseLattice_isUnimodular P hP) ((hloc Λ hΛ).1 hU P hP)
end GlobalTheory.RowsOrb.ExGenus
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem IsHypFrame.mem_dual_glue (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) (v : V) :
    v ∈ dual h (sumS A e ⊔ L ⊔ sumS B f) ↔
      (∀ a, h (f a) v ∈ A a) ∧ (∀ a, h (e a) v ∈ B a) ∧ mid h e f v ∈ dual h L := by
  have hd := (dualBasic (𝓞 K) K V h H.symm star_algebraMap_ringOfIntegers_mem_range).2.2.1
  rw [hd, hd]
  simp only [Submodule.mem_inf, dualBasic_mem_dual, forall_sumS h]
  have k1 : ∀ a x, x ∈ A a ↔ ∀ y ∈ B a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, (hB a).mem_inv (h0 a)]
  have k2 : ∀ a x, x ∈ B a ↔ ∀ y ∈ A a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, ← ((hB a).inv (h0 a)).mem_inv (inv_ne_zero (h0 a)), inv_inv]
  have k3 : (∀ y ∈ L, h y (mid h e f v) ∈ (1 : Submodule (𝓞 K) K)) ↔ ∀ y ∈ L, h y v ∈ (1 : Submodule (𝓞 K) K) :=
    forall₂_congr fun y hy => by rw [H.pair_mid (hL y hy)]
  rw [k3, forall_congr' fun a => k1 a (h (f a) v), forall_congr' fun a => k2 a (h (e a) v)]
  tauto
end Space
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem IsHypFrame.unimodular_iff (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) :
    IsUnimodular h (sumS A e ⊔ L ⊔ sumS B f) ↔ ∀ w, Mid h e f w → (w ∈ dual h L ↔ w ∈ L) := by
  constructor
  · intro hu w hw
    rw [← H.mem_glue_of_mid (A := A) (B := B) hL hw, ← hu, H.mem_dual_glue hL h0 hB hA, hw.mid_eq]
    exact ⟨fun a => ⟨fun b => by rw [(hw b).2]; exact (A b).zero_mem,
      fun b => by rw [(hw b).1]; exact (B b).zero_mem, a⟩, fun a => a.2.2⟩
  · intro hu
    ext v
    rw [H.mem_dual_glue hL h0 hB hA, H.mem_glue hL, hu _ (H.mid_mid v)]
end Space
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Ideals
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem StarStable.zpow {I : FractionalIdeal (𝓞 K)⁰ K} (h0 : I ≠ 0) (hI : StarStable I) (n : ℤ) :
    StarStable (I ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hI.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hI.pow m).inv (pow_ne_zero _ h0)
end Ideals
end GlobalTheory.LoopC.RowGlue
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.Glue
open GlobalTheory.LoopC.RowGlue
theorem glue_isLattice_unimodular : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D), GlobalTheory.TypeAsm.Std D large₂ → ∀ L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X), Submodule.IsLattice D.host.E L → Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L → Submodule.IsLattice D.host.E (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) ∧ Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) := by
  intro D large₂ X _ L hL hU
  have H : IsHypFrame (VS D).hT X.eX X.fY := ⟨(VS D).herm, X.ee, X.ff, X.ef⟩
  have h0 : ∀ a, aaD D a ≠ 0 := fun a => zpow_ne_zero _ (ddS_ne_zero D)
  have hs : ∀ a, StarStable (aaD D a) := fun a => (ddS_stable D).zpow (ddS_ne_zero D) _
  have hmid : ∀ w ∈ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)),
      Mid (VS D).hT X.eX X.fY w := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  refine ⟨H.isLattice (A := fun a => aaD D a) (B := fun a => (aaD D a)⁻¹) h0 (fun a => inv_ne_zero (h0 a))
    (hL.fg.map _) ?_, (H.unimodular_iff (A := fun a => aaD D a) (B := fun a => (aaD D a)⁻¹) hmid
      (fun a => inv_ne_zero (h0 a)) (fun a => (hs a).inv (h0 a)) (fun a => (inv_inv _).symm)).2 ?_⟩
  · intro w hw
    have h1 : (⟨w, hw⟩ : GlobalTheory.RowsOrb.Wb X) ∈ Submodule.span D.host.E (L : Set (GlobalTheory.RowsOrb.Wb X)) := by
      rw [hL.span_eq_top]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (GlobalTheory.RowsOrb.Wb X).subtype) h1
    rw [Submodule.map_span] at h2
    exact h2
  · intro w hw
    have key : (⟨w, hw⟩ : GlobalTheory.RowsOrb.Wb X) ∈ Formalism.HermitianLatticesTheory.dual (GlobalTheory.RowsOrb.hb X) L ↔
        (⟨w, hw⟩ : GlobalTheory.RowsOrb.Wb X) ∈ L := by
      rw [show Formalism.HermitianLatticesTheory.dual (GlobalTheory.RowsOrb.hb X) L = L from hU]
    simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap] at key ⊢
    constructor
    · intro h
      exact ⟨⟨w, hw⟩, key.1 fun y hy => h y ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨w', hw', e⟩ _ ⟨y, hy, rfl⟩
      have e' : (⟨w, hw⟩ : GlobalTheory.RowsOrb.Wb X) = w' := Subtype.ext e.symm
      exact key.2 (e' ▸ hw') y hy
end GlobalTheory.RowsOrb.Glue
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.StabAct
open GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {D : D7} (X : HidaSetting D)
end GlobalTheory.RowsOrb.StabAct
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.RowsOrb.StabAct GlobalTheory.RowsOrb.Uniq
theorem GlobalTheory.RowsOrb.exists_gz_lmap : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), ∀ γ ∈ stabF D (X.Fu u),
    ∃ g : GlobalTheory.RowsOrb.Gz X u, ∀ Λ : Submodule (𝓞 D.host.E) (VS D).V,
      g • GlobalTheory.RowsOrb.Lmap X u Λ = GlobalTheory.RowsOrb.Lmap X u (Formalism.HermitianLatticesTheory.gmap γ Λ) := by
  intro D X u γ hγ
  obtain ⟨hiso, hXa, hz⟩ := hγ
  have hδ : ∀ x y, (VS D).hT (γ x) (γ y) = (VS D).hT x y := hiso
  have hδ' : ∀ x y, (VS D).hT (γ.symm x) (γ.symm y) = (VS D).hT x y := fun x y => by
    rw [← hδ, γ.apply_symm_apply, γ.apply_symm_apply]
  have hXr : (X.Fu u).Xa D.R.rS = Xs X := by
    simp only [FlagG.Xa, HidaSetting.Fu_e]
    congr 1
    ext v
    simp
  have hmap := hXa D.R.rS
  rw [hXr] at hmap
  have hX : ∀ x ∈ Xs X, γ x ∈ Xs X := fun x hx => by
    rw [← hmap]; exact Submodule.mem_map_of_mem hx
  have hX' : ∀ x ∈ Xs X, γ.symm x ∈ Xs X := fun x hx => by
    rw [← hmap] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have h1 := fun w (hw : w ∈ GlobalTheory.RowsOrb.Wb X) a => orth_e γ hδ hX' hw a
  have h2 := fun w (hw : w ∈ GlobalTheory.RowsOrb.Wb X) a => orth_e γ.symm hδ' (fun x hx => by simpa using hX x hx) hw a
  have hz' : γ (X.zu u) = X.zu u := by rw [← HidaSetting.flagZVector]; exact hz
  let e := ge X γ h1 h2 hX hX'
  have he : ∀ w, ((e w : GlobalTheory.RowsOrb.Wb X) : (VS D).V) = P (VS D).hT X.eX X.fY (γ w) := fun w => rfl
  have he' : ∀ w, ((e.symm w : GlobalTheory.RowsOrb.Wb X) : (VS D).V) = P (VS D).hT X.eX X.fY (γ.symm w) := fun w => rfl
  have hi : e ∈ Formalism.HermitianLatticesTheory.isom (GlobalTheory.RowsOrb.hb X) := by
    intro x y
    rw [GlobalTheory.RowsOrb.hb_apply, GlobalTheory.RowsOrb.hb_apply, he, he, P_apply, P_apply,
      P_iso hh X.ee (orth_e γ hδ hX' x.2) (orth_e γ hδ hX' y.2), hδ]
  have hs : (⟨e, hi⟩ : Formalism.HermitianLatticesTheory.isom (GlobalTheory.RowsOrb.hb X)) ∈ GlobalTheory.RowsOrb.Gz X u := by
    rw [MulAction.mem_stabilizer_iff]
    show e (GlobalTheory.RowsOrb.zb X u) = GlobalTheory.RowsOrb.zb X u
    apply Subtype.ext
    rw [he, GlobalTheory.RowsOrb.zb_coe, hz']
    exact P_Wb X (GlobalTheory.RowsOrb.zb X u).2
  refine ⟨⟨⟨e, hi⟩, hs⟩, fun Λ => ?_⟩
  have hback : (Formalism.HermitianLatticesTheory.gmap γ Λ).map
      (((γ.symm : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars
        (𝓞 D.host.E)) = Λ := by
    ext v
    simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hv
      exact ⟨γ v, ⟨v, hv, rfl⟩, by simp⟩
  show Formalism.HermitianLatticesTheory.gmap e (GlobalTheory.RowsOrb.Lmap X u Λ) = _
  ext w'
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := transport X u (γ : (VS D).V →ₗ[D.host.E] (VS D).V) hX Λ ((GlobalTheory.RowsOrb.mem_Lmap X u Λ w).1 hw)
    exact (GlobalTheory.RowsOrb.mem_Lmap X u _ _).2 h
  · intro hw'
    refine ⟨e.symm w', ?_, e.apply_symm_apply w'⟩
    have h := transport X u ((γ.symm : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V) hX'
      (Formalism.HermitianLatticesTheory.gmap γ Λ) ((GlobalTheory.RowsOrb.mem_Lmap X u _ w').1 hw')
    rw [hback] at h
    exact (GlobalTheory.RowsOrb.mem_Lmap X u _ _).2 h
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.Parts
open GlobalTheory.RowsOrb.Uniq
variable {D : D7} (X : HidaSetting D)
theorem xlam_split (u : D.what₂.Word) (M : Submodule (𝓞 D.host.E) (VS D).V)
    (hM : ∀ x ∈ M, ∀ a, (VS D).hT (X.eX a) x = 0 ∧ (VS D).hT (X.fY a) x = 0) :
    XLam (latSpanS (fun a => aaD D a) X.eX ⊔ M ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) (lf D (X.Fu u)) =
      XS D (X.Fu u) := by
  rw [XS_eq]
  show _ ⊓ toO (VS D) (Xsp (lf D (X.Fu u))) = _
  rw [Xsp_eq]
  refine le_antisymm ?_ (le_inf (le_sup_left.trans le_sup_left) fun y hy => lsS_le _ _ hy)
  rintro y ⟨hyΛ, hyX⟩
  have hyX' : y ∈ Submodule.span D.host.E (Set.range X.eX) := hyX
  obtain ⟨y1, hy1, b, hb, rfl⟩ := Submodule.mem_sup.mp hyΛ
  obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hy1
  have haX := lsS_le _ _ ha
  have hbY := lsS_le _ _ hb

  have hb0 : b = 0 := by
    have hpair : ∀ c, (VS D).hT (X.eX c) b = 0 := by
      intro c
      have h1 := orth_span (fun d => X.ee c d) hyX'
      have h2 := orth_span (fun d => X.ee c d) haX
      rw [map_add, map_add, h2, (hM m hm c).1, zero_add, zero_add] at h1
      exact h1
    rw [coord X.ef hbY]
    simp [hpair]
  subst hb0
  rw [add_zero] at hyX' ⊢

  have hmX : m ∈ Submodule.span D.host.E (Set.range X.eX) := by
    have := Submodule.sub_mem _ hyX' haX
    rwa [add_sub_cancel_left] at this
  have hm0 : m = 0 := by
    rw [coord (dual_symm GlobalTheory.RowsOrb.Uniq.hh X.ef) hmX]
    simp [(hM m hm _).2]
  rw [hm0, add_zero]
  exact ha
end GlobalTheory.RowsOrb.Parts
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowsOrb.Parts
theorem GlobalTheory.RowsOrb.parts_of_lat : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X)), XLam (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) (lf D (X.Fu u)) = XS D (X.Fu u) ∧ XLam (VS D).L0 (lf D (X.Fu u)) = XS D (X.Fu u) ∧ GlobalTheory.RowsOrb.Lmap X u (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) = L ∧ ∀ w : GlobalTheory.RowsOrb.Wb X, (w : (VS D).V) ∈ Lsub (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) (lf D (X.Fu u)) → w ∈ L := by
  intro D X u L
  refine ⟨xlam_split X u _ (map_perp X L), ?_, lmap_eq X u L, ?_⟩
  · rw [X.Lam_split]
    exact xlam_split X u X.Lb X.Lb_perp
  · intro w hw
    rw [Lsub, Submodule.mem_inf] at hw
    have hX : toO (VS D) (Xsp (lf D (X.Fu u))) =
        GlobalTheory.HermLat.rs (𝓞 D.host.E) (GlobalTheory.TypeAsm.F0 X u).X := by
      rw [GlobalTheory.RowsOrb.Uniq.fixedFrameOfWord_isotropicSpan_eq, Xsp_eq]
    have hmem : w ∈ GlobalTheory.RowsOrb.Lmap X u (latSpanS (fun a => aaD D a) X.eX ⊔
        L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔
        latSpanS (fun a => (aaD D a)⁻¹) X.fY) :=
      (GlobalTheory.RowsOrb.mem_Lmap X u _ w).mpr ((sup_le_sup inf_le_left hX.le) hw.1)
    rwa [lmap_eq X u L] at hmem
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem GlobalTheory.RowsOrb.exists_row_of_unimod : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X), Submodule.IsLattice D.host.E L → Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L → (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) → ∃ Λ ∈ Y.what₂ u, ∃ g : GlobalTheory.RowsOrb.Gz X u, g • GlobalTheory.RowsOrb.Lmap X u Λ = L := by
  intro D large₂ X Y u hStd L hL hU hprim
  obtain ⟨hlat, hun⟩ := GlobalTheory.RowsOrb.Glue.glue_isLattice_unimodular D large₂ X hStd L hL hU
  have hgen := GlobalTheory.RowsOrb.ExGenus.mem_genus_of_isUnimodular D large₂ hStd X u _ hlat hun
  obtain ⟨hx, hx0, hlm, hsub⟩ := GlobalTheory.RowsOrb.parts_of_lat D X u L
  have hzL : GlobalTheory.RowsOrb.zb X u ∈ L := by
    have h1 := (hprim 1).2 (Submodule.mem_one.2 ⟨1, map_one _⟩)
    rwa [one_smul] at h1
  have hzΛ : X.zu u ∈ latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY := by
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    exact ⟨GlobalTheory.RowsOrb.zb X u, hzL, rfl⟩
  have hfix0 := (X.Fu_fixed u).2.2.2.1
  have hlf : (lf D (X.Fu u)) = (⟨X.Fu u, X.zu u⟩ : Formalism.MainNotions.S.Lat.LFlag (VS D) D.R.rS (((D.mem u).A.T : ℕ) : D.host.E)) := by
    show (⟨X.Fu u, (X.Fu u).z⟩ : Formalism.MainNotions.S.Lat.LFlag (VS D) D.R.rS _) = _
    rw [X.flagZVector u]
  have hfix : FixedHyp D (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) (lf D (X.Fu u)) := by
    refine ⟨hlat, hun, ⟨?_, rfl⟩, ?_, ?_⟩
    · show (X.Fu u).z ∈ _
      rw [X.flagZVector u]; exact hzΛ
    · intro P
      rw [hx]
      rw [← hx0, hlf]
      exact hfix0 P
    · intro c hc
      have hc' : ((c • GlobalTheory.RowsOrb.zb X u : GlobalTheory.RowsOrb.Wb X) : (VS D).V) ∈ Lsub (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) (lf D (X.Fu u)) := by
        rw [Submodule.coe_smul, GlobalTheory.RowsOrb.zb_coe, ← X.flagZVector u]; exact hc
      obtain ⟨o, ho⟩ := Submodule.mem_one.1 ((hprim c).1 (hsub _ hc'))
      exact ⟨o, ho⟩
  have hrow : IsRowLat D (X.Fu u) (latSpanS (fun a => aaD D a) X.eX ⊔ L.map ((GlobalTheory.RowsOrb.Wb X).subtype.restrictScalars (𝓞 D.host.E)) ⊔ latSpanS (fun a => (aaD D a)⁻¹) X.fY) := ⟨hgen, hfix, hx⟩
  obtain ⟨Λ', ⟨hΛ', γ, hγ, hmap⟩, -⟩ := (Y.rowsOK u).2 _ hrow
  obtain ⟨g, hg⟩ := GlobalTheory.RowsOrb.exists_gz_lmap D X u γ hγ
  exact ⟨Λ', hΛ', g, by rw [hg, hmap, hlm]⟩
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_row_of_unimodular_lattice_primitive_vector : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X), Submodule.IsLattice D.host.E L → Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L → (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) → ∃ Λ ∈ Y.what₂ u, ∃ g : GlobalTheory.RowsOrb.Gz X u, g • GlobalTheory.RowsOrb.Lmap X u Λ = L := by
  first | exact @GlobalTheory.RowsOrb.exists_row_of_unimod | exact GlobalTheory.RowsOrb.exists_row_of_unimod | (intros; apply GlobalTheory.RowsOrb.exists_row_of_unimod <;> assumption)
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.StabSet
open GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowMean
theorem main : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (M₀ : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u)) (ψ : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u) → ℝ≥0∞), (∀ (s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.RowsOrb.hU X u)) (M : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u)), ψ (s • M) = ψ M) → GlobalTheory.Mass.Stable (GlobalTheory.RowsOrb.Gz X u) {L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X) | Submodule.IsLattice D.host.E L ∧ Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L ∧ (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) ∧ GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀} ∧ ∀ (g : GlobalTheory.RowsOrb.Gz X u) (L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X)), ψ (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (g • L)) = ψ (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L) := by
  intro D X u M₀ ψ hψ
  have hU : ∀ v, v ∈ GlobalTheory.RowsOrb.Ub X u ↔ GlobalTheory.RowsOrb.hb X (GlobalTheory.RowsOrb.zb X u) v = 0 :=
    fun v => GlobalTheory.RowsOrb.mem_Ub X u v
  have hπ : ∀ (g : GlobalTheory.RowsOrb.Gz X u) (L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X)),
      GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (g • L) =
        resZ (GlobalTheory.RowsOrb.hb X) hU g • GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L :=
    fun g L => StabSplit.latIn_smul (GlobalTheory.RowsOrb.hb X) (GlobalTheory.RowsOrb.Ub X u) g.1 (smul_compl _ hU g) L
  have hY : Stable (isom (GlobalTheory.RowsOrb.hU X u)) (genus (GlobalTheory.RowsOrb.hU X u) M₀) :=
    Transp.genus_stable (R := 𝓞 D.host.E) (K := D.host.E) (V := GlobalTheory.RowsOrb.Ub X u) (h := GlobalTheory.RowsOrb.hU X u) M₀
  refine ⟨?_, fun g L => by rw [hπ]; exact hψ _ _⟩
  rintro g L ⟨h1, h2, h3, h4⟩
  have H := Formalism.HermitianLatticesTheory.isomAct (𝓞 D.host.E) D.host.E (GlobalTheory.RowsOrb.Wb X) (GlobalTheory.RowsOrb.hb X) g.1.1 g.1.2 L
  refine ⟨H.2.2.2.2.2 h1, H.2.2.2.1.2 h2, fun t => ?_, ?_⟩
  · have hg : g.1.1 (GlobalTheory.RowsOrb.zb X u) = GlobalTheory.RowsOrb.zb X u := g.2
    have hs : g.1.1.symm (t • GlobalTheory.RowsOrb.zb X u) = t • GlobalTheory.RowsOrb.zb X u :=
      g.1.1.symm_apply_eq.2 (by rw [map_smul, hg])
    change t • GlobalTheory.RowsOrb.zb X u ∈ Formalism.HermitianLatticesTheory.gmap (g.1.1 : GlobalTheory.RowsOrb.Wb X ≃ₗ[D.host.E] GlobalTheory.RowsOrb.Wb X) L ↔ _
    rw [isomAct_mem_gmap, hs, h3]
  · let s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.RowsOrb.hU X u) := resZ (GlobalTheory.RowsOrb.hb X) hU g
    have k : s • GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L ∈ genus (GlobalTheory.RowsOrb.hU X u) M₀ := hY s _ h4
    have e : GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (g • L) = s • GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L := hπ g L
    exact Eq.mpr (congrArg (fun N => N ∈ genus (GlobalTheory.RowsOrb.hU X u) M₀) e) k
end GlobalTheory.RowsOrb.StabSet
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.gluedLattices_stable_under_vectorStabilizer : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (M₀ : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u)) (ψ : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u) → ℝ≥0∞), (∀ (s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.RowsOrb.hU X u)) (M : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Ub X u)), ψ (s • M) = ψ M) → GlobalTheory.Mass.Stable (GlobalTheory.RowsOrb.Gz X u) {L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X) | Submodule.IsLattice D.host.E L ∧ Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L ∧ (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) ∧ GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀} ∧ ∀ (g : GlobalTheory.RowsOrb.Gz X u) (L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X)), ψ (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (g • L)) = ψ (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L) := by
  first | exact @GlobalTheory.RowsOrb.StabSet.main | exact GlobalTheory.RowsOrb.StabSet.main | (intros; apply GlobalTheory.RowsOrb.StabSet.main <;> assumption)
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_isLattice (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : Submodule.IsLattice D.host.E Λ) : Submodule.IsLattice D.host.E (Lmap X u Λ) := by
  refine ⟨?_, ?_⟩
  · have hfg : (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))).FG := hΛ.fg.map _
    haveI : Module.Finite (𝓞 D.host.E) (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) := Module.Finite.iff_fg.2 hfg
    haveI : IsNoetherian (𝓞 D.host.E) (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    refine Submodule.FG.of_le_of_isNoetherian (T := Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) ?_
    intro w hw
    rw [mem_Lmap] at hw
    obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hw
    refine ⟨l, hl, ?_⟩
    apply Subtype.ext
    change pr X l = (w : (VS D).V)
    have hx0 : pr X x = 0 := pr_X X ((mem_XO X u x).1 hx)
    calc pr X l = pr X (l + x) := by rw [map_add, hx0, add_zero]
      _ = pr X w := by rw [hlx]
      _ = w := pr_Wb X w.2
  · rw [eq_top_iff]
    intro w _
    obtain ⟨o, ho, hmem⟩ := exists_smul_mem_lat Λ hΛ (w : (VS D).V)
    have h1 : o • w ∈ Lmap X u Λ := by
      rw [mem_Lmap]
      exact Submodule.mem_sup_left hmem
    have ho' : ((o : D.host.E)) ≠ 0 := by simpa using ho
    have e : w = ((o : D.host.E)⁻¹) • (o • w) := by
      rw [← algebraMap_smul D.host.E o w, smul_smul]
      have : (o : D.host.E)⁻¹ * algebraMap (𝓞 D.host.E) D.host.E o = 1 := inv_mul_cancel₀ ho'
      rw [this, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_prim (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hF : FixedHyp D Λ (lf D (X.Fu u))) (t : D.host.E) :
    t • zb X u ∈ Lmap X u Λ ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  rw [mem_Lmap, Submodule.coe_smul, zb_coe, Submodule.mem_one]
  have hXsp : Xsp (lf D (X.Fu u)) = Submodule.span D.host.E (Set.range X.eX) := by
    show (X.Fu u).X = _
    rw [FlagG.X, X.Fu_e]
  have hz : (lf D (X.Fu u)).fl.z = X.zu u := X.flagZVector u
  constructor
  · intro h
    obtain ⟨l, hl, x, hx, hsum⟩ := Submodule.mem_sup.1 h
    have hxX := (mem_XO X u x).1 hx
    have hzo : t • X.zu u ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      rw [map_smul]
      rw [hT_span_left X.eX (X.zu u) (fun a => (X.zu_orth u a).1) hy, smul_zero]
    have hxo : x ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      exact hT_span_left X.eX x (fun a => hT_span_right X.eX (X.eX a) (fun b => X.ee a b) hxX) hy
    have hl' : l = t • X.zu u - x := by rw [← hsum, add_sub_cancel_right]
    have hlo : l ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [hl']; exact Submodule.sub_mem _ hzo hxo
    have hmem : t • (lf D (X.Fu u)).fl.z ∈ Lsub Λ (lf D (X.Fu u)) := by
      rw [hz]
      unfold Lsub Lrep
      rw [hXsp]
      refine Submodule.mem_inf.2 ⟨?_, hzo⟩
      rw [← hsum]
      exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hl, hlo⟩) hxX
    obtain ⟨o, ho⟩ := hF.2.2.2.2 t hmem
    exact ⟨o, ho⟩
  · rintro ⟨o, rfl⟩
    apply Submodule.mem_sup_left
    have hzΛ : X.zu u ∈ Λ := by
      have := hF.2.2.1.1
      rwa [hz] at this
    rw [algebraMap_smul]
    exact Λ.smul_mem o hzΛ
end GlobalTheory.RowsOrb.Basic
end
end
section
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section A
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end A
end Formalism.MainNotions.LatticeGluingRadicals
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7}
variable (X : HidaSetting D)
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_unimod (Y : Full X) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ ∈ Y.what₂ u) :
    Formalism.HermitianLatticesTheory.IsUnimodular (hb X) (Lmap X u Λ) := by
  have hrow := (Y.rowsOK u).1 Λ hΛ
  have hU : Formalism.HermitianLatticesTheory.dual (VS D).hT Λ = Λ := hrow.2.1.2.1
  have memΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, (VS D).hT y x ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
    intro x
    rw [← mem_hdual_iff, hU]
  obtain ⟨f, L, hff, hef, hL, hz, hΛeq⟩ := Y.split u Λ hΛ
  simp only [X.Fu_e] at hef hL
  rw [X.Fu_e] at hΛeq
  unfold Formalism.HermitianLatticesTheory.IsUnimodular
  apply le_antisymm
  · intro w hw
    rw [mem_hdual_iff] at hw
    have hwW := (mem_Wb X _).1 w.2
    obtain ⟨w', hw'⟩ : ∃ w' : (VS D).V, w' = (w : (VS D).V) - ∑ a, (VS D).hT (f a) w • X.eX a := ⟨_, rfl⟩
    have hfe : ∀ a b, (VS D).hT (f b) (X.eX a) = if a = b then 1 else 0 := by
      intro a b
      rw [a_herm, hef]
      split_ifs <;> simp
    have hw'f : ∀ b, (VS D).hT (f b) w' = 0 := by
      intro b
      rw [hw']
      simp only [map_sub, map_sum, map_smul, hfe, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have hw'e : ∀ b, (VS D).hT (X.eX b) w' = 0 := by
      intro b
      rw [hw']
      simp only [map_sub, map_sum, map_smul, X.ee, (hwW b).1, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        sub_zero]
    have hw'Λ : w' ∈ Λ := by
      rw [memΛ]
      intro y hy
      rw [hΛeq] at hy
      obtain ⟨y1, hy1, y3, hy3, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨y0, hy0, l, hl, rfl⟩ := Submodule.mem_sup.1 hy1
      have h0 : (VS D).hT y0 w' = 0 := hT_span_left X.eX w' hw'e (latSpan_le (Formalism.L2.SG.Saturated.aaS D) X.eX hy0)
      have h3 : (VS D).hT y3 w' = 0 := hT_span_left f w' hw'f (latSpan_le (fun a => (Formalism.L2.SG.Saturated.aaS D a)⁻¹) f hy3)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h0, h3, zero_add, add_zero]
      have hle : ∀ a, (VS D).hT l (X.eX a) = 0 := by
        intro a; rw [a_herm, (hL l hl a).1, star_zero]
      have e1 : (VS D).hT l w' = (VS D).hT l w := by
        rw [hw']
        simp only [map_sub, map_sum, map_smul, hle, smul_zero, Finset.sum_const_zero, sub_zero]
      have hpl : pW X l ∈ Lmap X u Λ := by
        rw [mem_Lmap, pW_coe, pr_apply]
        have e0 : ∑ a, (VS D).hT (X.eX a) l • X.fY a = 0 := by
          simp only [(hL l hl _).1, zero_smul, Finset.sum_const_zero]
        rw [e0, sub_zero]
        refine Submodule.sub_mem_sup ?_ ?_
        · rw [hΛeq]
          exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
        · rw [mem_XO]
          exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have h2 := hw _ hpl
      rw [hb_apply, pW_coe, pr_apply] at h2
      have e2 : (VS D).hT (l - ∑ a, (VS D).hT (X.fY a) l • X.eX a - ∑ a, (VS D).hT (X.eX a) l • X.fY a) w =
          (VS D).hT l w := by
        simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.map_smulₛₗ, LinearMap.smul_apply, (hwW _).1, (hwW _).2, smul_zero, Finset.sum_const_zero,
          sub_zero]
      rw [e1, ← e2]
      exact h2
    show (w : (VS D).V) ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 D.host.E) (GlobalTheory.TypeAsm.F0 X u).X
    have e3 : (w : (VS D).V) = w' + ∑ a, (VS D).hT (f a) w • X.eX a := by rw [hw', sub_add_cancel]
    rw [e3]
    refine Submodule.add_mem_sup hw'Λ ?_
    rw [mem_XO]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro w hw
    rw [mem_hdual_iff]
    intro y hy
    rw [hb_apply]
    rw [mem_Lmap] at hw hy
    obtain ⟨l1, hl1, x1, hx1, h1⟩ := Submodule.mem_sup.1 hy
    obtain ⟨l2, hl2, x2, hx2, h2⟩ := Submodule.mem_sup.1 hw
    have hx1' := (mem_XO X u x1).1 hx1
    have hx2' := (mem_XO X u x2).1 hx2
    have hyW := (mem_Wb X _).1 y.2
    have hwW := (mem_Wb X _).1 w.2

    have ea : (VS D).hT x1 w = 0 := hT_span_left X.eX w (fun a => (hwW a).1) hx1'

    have eb : (VS D).hT (y : (VS D).V) x2 = 0 :=
      hT_span_right X.eX _ (fun a => by rw [a_herm, (hyW a).1, star_zero]) hx2'
    have ec : (VS D).hT x1 x2 = 0 :=
      hT_span_left X.eX x2 (fun a => hT_span_right X.eX (X.eX a) (fun b => X.ee a b) hx2') hx1'
    have ed : (VS D).hT l1 x2 = 0 := by
      have := eb; rw [← h1, map_add, LinearMap.add_apply, ec, add_zero] at this; exact this
    have key : (VS D).hT (y : (VS D).V) w = (VS D).hT l1 l2 := by
      rw [← h1, map_add, LinearMap.add_apply, ea, add_zero, ← h2, map_add, ed, add_zero]
    rw [key]
    exact (memΛ l2).1 hl2 l1 hl1
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
theorem lmap_basic : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word),
    GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Submodule.IsLattice D.host.E (GlobalTheory.RowsOrb.Lmap X u Λ) ∧
      Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) (GlobalTheory.RowsOrb.Lmap X u Λ) ∧
      ∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ GlobalTheory.RowsOrb.Lmap X u Λ ↔
        t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  intro D large₂ X Y u _ Λ hΛ
  have hF : FixedHyp D Λ (lf D (X.Fu u)) := ((Y.rowsOK u).1 Λ hΛ).2.1
  exact ⟨lmap_isLattice X u Λ hF.1, lmap_unimod X Y u Λ hΛ, lmap_prim X u Λ hF⟩
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.orbit_lattice_unimodular_and_primitive : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Submodule.IsLattice D.host.E (GlobalTheory.RowsOrb.Lmap X u Λ) ∧ Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) (GlobalTheory.RowsOrb.Lmap X u Λ) ∧ ∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ GlobalTheory.RowsOrb.Lmap X u Λ ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  first | exact @GlobalTheory.RowsOrb.Basic.lmap_basic | exact GlobalTheory.RowsOrb.Basic.lmap_basic | (intros; apply GlobalTheory.RowsOrb.Basic.lmap_basic <;> assumption)
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb
set_option maxHeartbeats 4000000
theorem rowsOrbC : GlobalTheory.TypeAsm.RowsOrbC := by
  intro D large₂ X Y u hS W HW hEmb φ hφ Λ₀ hΛ₀
  obtain ⟨e, he, heX⟩ := GlobalTheory.T.anisotropicOrthogonal_isometric_definiteModel D X u W HW hEmb
  have hlat := GlobalTheory.T.definiteQuotientLattice_eq_image_anisotropicPart D X u W e heX
  set M₀ := GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (GlobalTheory.RowsOrb.Lmap X u Λ₀) with hM₀
  obtain ⟨hψ, hgen, horb⟩ := GlobalTheory.T.isometry_transports_genus_orbitSum D.host.E (GlobalTheory.RowsOrb.Ub X u) W (GlobalTheory.RowsOrb.hU X u) HW.B.flip e he φ hφ M₀
  obtain ⟨hcm, -, -, -, hf, -, -, -, -, -, -, -, hTu⟩ := GlobalTheory.T.unitaryHostFieldArithmeticConditions D large₂ hS
  obtain ⟨hTp, hsp⟩ := hTu u
  have hl0 := GlobalTheory.T.base_lattice_construction_holds D large₂ X Y u hS W HW hEmb Λ₀ hΛ₀
  rw [hlat Λ₀] at hl0
  obtain ⟨hM₀i, hM₀d⟩ := GlobalTheory.T.isometry_transports_discriminantModule D.host.E (GlobalTheory.RowsOrb.Ub X u) W (GlobalTheory.RowsOrb.hU X u) HW.B.flip e he M₀ _ hl0.1 hl0.2
  have hbs : (GlobalTheory.RowsOrb.hb X).IsSymm := ⟨fun a b => (VS D).herm.eq (a : (VS D).V) (b : (VS D).V)⟩
  have hz : GlobalTheory.RowsOrb.hb X (GlobalTheory.RowsOrb.zb X u) (GlobalTheory.RowsOrb.zb X u) = -((Tu D u : ℕ) : D.host.E) := X.zu_norm u
  have hrm := GlobalTheory.Mass.RowMean.main D.host.E (GlobalTheory.RowsOrb.Wb X) (GlobalTheory.RowsOrb.hb X) hcm hbs (Tu D u)
    (GlobalTheory.RowsOrb.zb X u) (GlobalTheory.RowsOrb.Ub X u) hTp hsp hz rfl (GlobalTheory.T.anisotropicOrthogonal_totallyPositiveDefinite D X u) M₀ hM₀i hM₀d
    (fun M => φ (GlobalTheory.Mass.Transp.img e M)) hψ
  simp only [hlat, ← hM₀, hgen]
  rw [horb, ← hf]
  refine Eq.trans ?_ hrm
  obtain ⟨hst, hinv⟩ := GlobalTheory.T.gluedLattices_stable_under_vectorStabilizer D X u M₀ (fun M => φ (GlobalTheory.Mass.Transp.img e M)) hψ
  have hinj : ∀ a ∈ (Y.what₂ u).filter (fun Λ => GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (GlobalTheory.RowsOrb.Lmap X u Λ) ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀),
      ∀ b ∈ (Y.what₂ u).filter (fun Λ => GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (GlobalTheory.RowsOrb.Lmap X u Λ) ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀),
      GlobalTheory.RowsOrb.Lmap X u a = GlobalTheory.RowsOrb.Lmap X u b → a = b := by
    intro a ha b hb hab
    exact GlobalTheory.T.rows_eq_of_stabilizer_conjugate_lattices D large₂ X Y u hS a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 1 ((one_smul (GlobalTheory.RowsOrb.Gz X u) (GlobalTheory.RowsOrb.Lmap X u a)).trans hab)
  refine Eq.trans ?_ (GlobalTheory.Mass.orbSum_eq_sum_reps (GlobalTheory.RowsOrb.Gz X u) (Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X))
    {L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X) | Submodule.IsLattice D.host.E L ∧ Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L ∧ (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) ∧ GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀} (fun L => φ (GlobalTheory.Mass.Transp.img e (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) L))) hst (fun g L => hinv g L)
    (((Y.what₂ u).filter (fun Λ => GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (GlobalTheory.RowsOrb.Lmap X u Λ) ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.RowsOrb.hU X u) M₀)).image (GlobalTheory.RowsOrb.Lmap X u)) ?_ ?_).symm
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun Λ hΛ => ?_
    congr 1
    show ENNReal.ofReal ((Nat.card (autLz D (X.Fu u) Λ) : ℝ)⁻¹) = _
    rw [GlobalTheory.T.card_row_automorphisms_eq_lattice_stabilizer D large₂ X Y u hS Λ (Finset.mem_filter.1 hΛ).1, cardE]
  · intro L hL
    obtain ⟨Λ, hΛ, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨hΛr, hΛg⟩ := Finset.mem_filter.1 hΛ
    obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.orbit_lattice_unimodular_and_primitive D large₂ X Y u hS Λ hΛr
    exact ⟨h1, h2, h3, hΛg⟩
  · intro L hL
    obtain ⟨Λ, hΛ, g, hg⟩ := GlobalTheory.T.exists_row_of_unimodular_lattice_primitive_vector D large₂ X Y u hS L hL.1 hL.2.1 hL.2.2.1
    refine ⟨GlobalTheory.RowsOrb.Lmap X u Λ, ⟨Finset.mem_image.2 ⟨Λ, Finset.mem_filter.2 ⟨hΛ, ?_⟩, rfl⟩, g, hg⟩, ?_⟩
    · have := hst g⁻¹ L hL
      erw [← hg, inv_smul_smul] at this
      exact this.2.2.2
    · rintro y ⟨hy, g', hg'⟩
      obtain ⟨Λ', hΛ', rfl⟩ := Finset.mem_image.1 hy
      congr 1
      exact GlobalTheory.T.rows_eq_of_stabilizer_conjugate_lattices D large₂ X Y u hS Λ' (Finset.mem_filter.1 hΛ').1 Λ hΛ (g⁻¹ * g') (by erw [mul_smul, hg', ← hg, inv_smul_smul])
end GlobalTheory.RowsOrb
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rowsGenus_weightedSumComparison : GlobalTheory.TypeAsm.RowsOrbC := by
  first | exact @GlobalTheory.RowsOrb.rowsOrbC | exact GlobalTheory.RowsOrb.rowsOrbC | (intros; apply GlobalTheory.RowsOrb.rowsOrbC <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.HermitianLatticesTheory GlobalTheory.Mass
namespace GlobalTheory.TypeAsm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem rowsMean : RowsMeanC := by
  intro D large₂ X Y u hStd W HW hEmb φ B hB hφ hbd
  have hOrb := GlobalTheory.T.rowsGenus_weightedSumComparison D large₂ X Y u hStd W HW hEmb
  have hLat := GlobalTheory.T.base_lattice_construction_holds D large₂ X Y u hStd W HW hEmb
  have hw : ∀ Λ, 0 ≤ wRow D (X.Fu u) Λ := fun Λ => by unfold wRow; positivity
  have hm : 0 ≤ massRows D (X.Fu u) (Y.what₂ u) := Finset.sum_nonneg fun Λ _ => hw Λ
  rw [ENNReal.ofReal_mul hm]
  unfold massRows
  rw [ENNReal.ofReal_sum_of_nonneg fun Λ _ => hw Λ]
  refine GlobalTheory.RowsMean.sum_le_of_classes (Y.what₂ u) (fun Λ => GlobalTheory.DegAsm.lat0 (F0 X u) W.subtype Λ)
    (Formalism.HermitianLatticesTheory.genus HW.B.flip) (Submodule.IsLattice D.host.E) (fun Λ hΛ => (hLat Λ hΛ).1.1)
    (fun a b ha hb => GlobalTheory.RowsMean.genus_eq_iff _ ha hb) _ _ _ ?_
  intro Λ₀ hΛ₀
  have h1 := hOrb φ hφ Λ₀ hΛ₀
  have h2 := hOrb (fun _ => 1) (fun _ _ => rfl) Λ₀ hΛ₀
  simp only [mul_one] at h2
  rw [h1, h2, mul_assoc]
  gcongr
  refine (hbd Λ₀ hΛ₀).trans ?_
  rw [ENNReal.ofReal_mul (GlobalTheory.RowsMean.mass_nonneg _ _)]
  gcongr
  exact GlobalTheory.RowsMean.mass_le_orbMass _ _
end GlobalTheory.TypeAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TypeAsm.RowsMeanC := by
  first | exact @GlobalTheory.TypeAsm.rowsMean | exact GlobalTheory.TypeAsm.rowsMean | (intros; apply GlobalTheory.TypeAsm.rowsMean <;> assumption)
