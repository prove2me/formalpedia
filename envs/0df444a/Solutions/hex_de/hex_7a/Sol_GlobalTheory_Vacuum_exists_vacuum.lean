-- Prove2me | solution 1 for GlobalTheory.Vacuum.exists_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:35.418129+00:00
-- url     : https://prove2.me/submissions/fa85f98a-377e-45a8-880d-29e3d135905c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_3e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDetStatement
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExistStatement
import Definitions.hex_f9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasisStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetAverageProdFundamentalDomainPlaneLatticePowStatement
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprimeStatement
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorPowFractionalIdealNonarchSizeStatement
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeterminantIdealHermitianLatticeBasisStatement
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOneStatement
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Theorems.hex_eb.hex_ee.Thm_GlobalTheory_Vacuum_evenTheta_properties_curveLattice
import Theorems.hex_dd.hex_39.Thm_GlobalTheory_Vacuum_normSq_pullB
import Theorems.hex_29.hex_7a.Thm_GlobalTheory_Vacuum_lamC_coe
import Theorems.hex_48.hex_56.Thm_GlobalTheory_Vacuum_mem_Qbar_of_pow
import Theorems.hex_20.hex_5c.Thm_GlobalTheory_Vacuum_exists_kappa
import Theorems.hex_80.hex_76.Thm_GlobalTheory_Vacuum_Iop_smul
import Theorems.hex_be.hex_e6.Thm_GlobalTheory_Vacuum_smul_mem_ThSp
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_Vacuum_normSq_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_NormSum_exists_lattice_of_adelic_point
import Theorems.hex_87.hex_7d.Thm_GlobalTheory_PullNorm_normSq_pullB
import Theorems.hex_09.hex_e3.Thm_GlobalTheory_T_admissible_characters_exist
import Theorems.hex_ec.hex_4e.Thm_GlobalTheory_T_coords_along_orthonormal_realSubfield_basis
import Theorems.hex_35.hex_be.Thm_GlobalTheory_T_intertwinerUnitary_all
import Theorems.hex_24.hex_d5.Thm_GlobalTheory_T_localBasisLattice_index_coprime
import Theorems.hex_d0.hex_7f.Thm_GlobalTheory_T_orthoProductTheta_mem_thetaSpace_of_lattice
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_T_standardPairLattice_locally_orthonormal_basis
import Theorems.hex_e2.hex_94.Thm_GlobalTheory_T_thetaPullbackConstant_sq_eq_det
import Theorems.hex_55.hex_43.Thm_GlobalTheory_T_thetaTaylorCoeffs_algebraic_at_complexMultiplication
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_18.hex_27.Thm_GlobalTheory_UnitaryTheta_normSq_smul
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.Vacuum
namespace GlobalTheory.Vacuum
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ →
    ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ N N' : ℕ, Even (N * N') →
      ∃ e0 : VC D N N' → ℂ, oddE0 D cc δ t0 N N' e0 ∧ e0 ≠ 0 := by
  intro D cc δ hC t0 ht N N' hN
  have hG := (GlobalTheory.InducedType.induced_type D).1
  have hSD : ∀ n, SD D (stdL D n) := fun n => by
    obtain ⟨Lt, h1, h2, -⟩ := exists_lattice_of_adelic_point D n
    exact h2 ▸ (h1 1).2
  obtain ⟨hd, h0, hth⟩ := evenTheta_properties_curveLattice D cc δ hC t0 ht
  have hK0 : KLat D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') := Or.inr ⟨_, _, hSD N, hSD N', rfl⟩
  have hKb : ∀ b : Fin (fF D * N * N') → Matrix (Fin N') (Fin N) D.host.E, OnB D b →
      KLat D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) := fun b hb => Or.inl ⟨_, b, hb, rfl⟩
  have hP : ∀ b : Fin (fF D * N * N') → Matrix (Fin N') (Fin N) D.host.E, OnB D b →
      pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0) ∈ ThSp D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) := by
    intro b hb
    obtain ⟨-, -, hpar, hmem, -⟩ := GlobalTheory.T.coords_along_orthonormal_realSubfield_basis D hG cc δ N N' _ b hb
    exact GlobalTheory.T.orthoProductTheta_mem_thetaSpace_of_lattice D _ N N' _ b _ hpar hmem hd hth
  obtain ⟨b₀, hb₀, hl₀⟩ := GlobalTheory.T.standardPairLattice_locally_orthonormal_basis D N N' hN 2 Nat.prime_two
  obtain ⟨κ, hκ, hκv⟩ := exists_kappa D N N' _ b₀ hb₀ hl₀ (hSD N) (hSD N')
  obtain ⟨hκQ, hκ1⟩ := id hκ
  have hκn : ‖κ‖ = 1 := hκ1 (Qbar : IntermediateField ℚ ℂ).val.toRingHom
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκn
  obtain ⟨-, u1, u2, u3⟩ := GlobalTheory.T.intertwinerUnitary_all D cc δ hC N N' _ _ (hKb b₀ hb₀) hK0 _ (hP b₀ hb₀)
  have hE : ThetaVectorUpToUnits D (tor0 D cc δ) t0 (stdL D N) (stdL D N') (fun z => κ * Iop D (tor0 D cc δ)
      (LaB D (tor0 D cc δ) b₀) (La0 D (tor0 D cc δ) N N')
      (pullB D (tor0 D cc δ) b₀ (GL3Theta.th0 (lamOf D cc δ) t0)) z) := ⟨b₀, κ, hb₀, hκ, rfl⟩
  refine ⟨_, ⟨smul_mem_ThSp D _ _ κ _ u1,
    (GlobalTheory.T.thetaTaylorCoeffs_algebraic_at_complexMultiplication D cc δ hC t0 ht N N' _ _ (hSD N) (hSD N') hN _ hE).1, ?_, hE, ?_⟩, ?_⟩
  · rw [normSq_smul D _ _ κ hκn, u2]
    refine normSq_pullB D cc δ hC b₀ hb₀ _ fun ω hω z => ?_
    obtain ⟨m, -, hm⟩ := hth ω hω
    rw [← hm z, norm_mul, norm_zpow]; simp
  · intro p hp lam _
    obtain ⟨b, hb, hl⟩ := GlobalTheory.T.standardPairLattice_locally_orthonormal_basis D N N' hN p hp.out
    obtain ⟨c, ζ, m, hm, hζ, hc, hpull⟩ := GlobalTheory.T.thetaPullbackConstant_sq_eq_det D cc δ hC t0 ht N N' _ b₀ b hb₀ hb
    obtain ⟨μ, hμ, hI⟩ := GlobalTheory.T.admissible_characters_exist D cc δ hC N N' _ _ _ (hKb b₀ hb₀) (hKb b hb) hK0 _ (hP b₀ hb₀)
    have hζQ : ζ ∈ Qbar := mem_Qbar_of_pow hm (hζ ▸ one_mem _)
    have hμQ : μ ∈ Qbar := mem_Qbar_of_pow (n := 8) (by norm_num) (hμ ▸ one_mem _)
    set u := phiQ D (((Matrix.of fun i j => hYY D (b j) (b₀ i)).det : D.host.K) : D.host.E) with hu
    have hc' : c ^ 2 = ζ * (u : ℂ) := hc
    have hcQ : c ∈ Qbar := mem_Qbar_of_pow (n := 2) (by norm_num) (hc' ▸ mul_mem hζQ u.2)
    have n1 : ‖lam ⟨ζ, hζQ⟩‖ = 1 := by
      have : (⟨ζ, hζQ⟩ : Qbar) ^ m = 1 := Subtype.ext (by simpa using hζ)
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 ?_
      rw [← norm_pow, ← map_pow, this]; simp
    have n2 : ‖lam ⟨μ, hμQ⟩‖ = 1 := by
      have : (⟨μ, hμQ⟩ : Qbar) ^ 8 = 1 := Subtype.ext (by simpa using hμ)
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 ?_
      rw [← norm_pow, ← map_pow, this]; simp
    have n3 : ‖lam ⟨c, hcQ⟩‖ = ‖lam ⟨κ, hκQ⟩‖ := by
      have : (⟨c, hcQ⟩ : Qbar) ^ 2 = ⟨ζ, hζQ⟩ * u := Subtype.ext (by simpa using hc')
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (n := 2) (by norm_num)).1 ?_
      rw [← norm_pow, ← map_pow, this, map_mul, norm_mul, n1, one_mul, ← hκv p lam b hb hl,
        ← lamC_coe lam ⟨κ, hκQ⟩]
    have n4 : ‖lam ⟨κ, hκQ⟩‖ ≠ 0 := by
      rw [norm_ne_zero_iff, map_ne_zero]
      exact fun h => hκ0 (congrArg Subtype.val h)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact n4 (by rw [← n3]; exact norm_eq_zero.2 (map_zero lam))
    have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
    let ε : Qbar := ⟨κ, hκQ⟩ / (⟨c, hcQ⟩ * ⟨μ, hμQ⟩)
    have hε : (ε : ℂ) = κ / (c * μ) := by simp [ε]
    refine ⟨b, ε, hb, hl, ε.2, ?_, ?_, ?_⟩
    · rw [lamC_coe]
      simp only [ε, map_div₀, map_mul, norm_div, norm_mul, n2, n3, mul_one]
      exact div_self n4
    · exact GlobalTheory.T.localBasisLattice_index_coprime D hG cc δ N N' _ _ _ b p hp.out
        (GlobalTheory.T.theta_space_selfDual_pair_at_most_line D hG cc δ hC N N' _ hK0).2.2.2.2.1 hl
    · rw [hpull, Iop_smul, hI, hε]
      funext z
      field_simp
  · intro h
    have h1 : Iop D (tor0 D cc δ) (LaB D (tor0 D cc δ) b₀) (La0 D (tor0 D cc δ) N N')
        (pullB D (tor0 D cc δ) b₀ (GL3Theta.th0 (lamOf D cc δ) t0)) = fun _ => 0 := by
      funext z
      exact (mul_eq_zero.1 (congrFun h z)).resolve_left hκ0
    rw [h1] at u3
    have h2 := congrFun u3 0
    simp [Iop, U, pullB, coordB, h0] at h2
end GlobalTheory.Vacuum
