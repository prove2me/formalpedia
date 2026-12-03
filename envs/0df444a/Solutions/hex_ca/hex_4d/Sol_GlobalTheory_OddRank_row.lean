-- Prove2me | solution 1 for GlobalTheory.OddRank.row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:23.570366+00:00
-- url     : https://prove2.me/submissions/7f06a2c3-9310-467c-8a52-e0e47cbf34e5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_9f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitPart
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvalues
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfEquivariant
import Definitions.hex_78.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexImageOneSubComplexLinearEquiv
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexNeZeroOfMoves
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSqNormEmbT
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddings
import Definitions.hex_c0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLattices
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_OddRank_present
import Theorems.hex_df.hex_e4.Thm_GlobalTheory_OddRank_ev_idx
import Theorems.hex_fb.hex_08.Thm_GlobalTheory_OddRank_chi_split
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_cf.hex_c7.Thm_GlobalTheory_OddRank_exists_idem
import Theorems.hex_84.hex_c6.Thm_GlobalTheory_OddRank_phase_conj
import Theorems.hex_83.hex_83.Thm_GlobalTheory_OddRank_exists_sol
import Theorems.hex_ec.hex_6c.Thm_GlobalTheory_OddRank_scalar_id
import Theorems.hex_9f.hex_60.Thm_GlobalTheory_OddRank_sq_phase
import Theorems.hex_3c.hex_8a.Thm_GlobalTheory_OddRank_prin_eq
import Theorems.hex_2e.hex_9f.Thm_GlobalTheory_OddRank_one_eq
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_OddRank_scal_comm
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_OddRank_const
import Theorems.hex_40.hex_51.Thm_GlobalTheory_OddRank_phase_ne
import Theorems.hex_73.hex_1c.Thm_GlobalTheory_OddRank_sN_sq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_3a.hex_01.Thm_Formalism_Q3_sgn_one
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_13.hex_e9.Thm_GlobalTheory_InertParity_idx_std
import Theorems.hex_22.hex_8f.Thm_GlobalTheory_InertParity_sgn_one
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_bb.hex_4c.Thm_GlobalTheory_InertSign_embT_conj
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_InertSign_moves_one
import Theorems.hex_7f.hex_da.Thm_GlobalTheory_InertSign_sd_of_moves
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_75.hex_66.Thm_GlobalTheory_NormSum_mem_ratG_intG
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_RatEqui_adj_one
import Theorems.hex_f5.hex_8c.Thm_GlobalTheory_RatEqui_embT_conj
import Theorems.hex_29.hex_59.Thm_GlobalTheory_RatEqui_mulV_mulV
import Theorems.hex_5a.hex_fa.Thm_GlobalTheory_RatEqui_mulV_one
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_RatEqui_mulV_sub_right
import Theorems.hex_f7.hex_cd.Thm_GlobalTheory_RatEqui_pull_eq
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_c6.hex_7e.Thm_GlobalTheory_RatRow_adj_one_sub
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_RatRow_det_adj
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_RatRow_hf_unitary
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_RatRow_isRat_one
import Theorems.hex_be.hex_eb.Thm_GlobalTheory_RatRow_klat
import Theorems.hex_92.hex_ee.Thm_GlobalTheory_RatRow_moves_one
import Theorems.hex_31.hex_13.Thm_GlobalTheory_RatRow_sd_of_moves
import Theorems.hex_2c.hex_f4.Thm_GlobalTheory_ThetaLatIndex_theta_lattice_index
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_ThetaStab_moves_one
import Theorems.hex_8a.hex_50.Thm_GlobalTheory_ThetaStab_mulV_theta_lattices
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_0a.hex_d0.Thm_GlobalTheory_TwoSidedDet_det_mulV
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_75.hex_db.Thm_GlobalTheory_VacuumScalar_exists_moves
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_VacuumScalar_sd_of_moves
import Theorems.hex_ab.hex_bf.Thm_GlobalTheory_WeilInter_klat
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.OddRank
open GlobalTheory.VacuumScalar GlobalTheory.NormSum.VacMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
open GlobalTheory.RatRow (adj_adj klat isRat_one hf_unitary det_adj adj_one_sub)
namespace GlobalTheory.OddRank
theorem _root_.solution (hc : Crv D cc δ) (hN : Even (N * N')) {e0 : VC D N N' → ℂ}
    (he : e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N')) (W : WeilO D cc δ N N' e0) {γA : GA D N}
    {γ : Matrix (Fin N) (Fin N) D.host.E} (hr : IsRat D (γA : GL (Fin N) (AE D)) γ) (hdet : (1 - γ).det ≠ 0)
    {a : D.what₂.Tau → ℤ} (ha : ∀ τ, 2 * a τ = W.ep' * W.chV'.n τ - (N' : ℤ)) :
    W.Om γA 1 e0 = fun z => (∏ τ, embT D τ γ.det ^ (-(a τ))) * pull D (tor0 D cc δ) γ 1 e0 z := by
  have hu : γ * adj D γ = 1 := (mem_ratG_intG D N).2.2.2.1 γA γ hr
  have hu' : adj D γ * γ = 1 := mul_eq_one_comm.1 hu
  obtain ⟨L, hL⟩ := exists_moves γA
  obtain ⟨-, hden, hmov⟩ := GlobalTheory.ThetaStab.mulV_theta_lattices D cc δ hc N N'
  let u : VC D N N' ≃ₗ[ℂ] VC D N N' := LinearEquiv.ofLinear (mulV D 1 (adj D γ)) (mulV D 1 γ)
    (LinearMap.ext fun z => by simp [mulV_mulV, hu, mulV_one])
    (LinearMap.ext fun z => by simp [mulV_mulV, hu', mulV_one])
  have us : ∀ z, u.symm z = mulV D 1 γ z := fun _ => rfl
  have hid : LinearMap.id - (u.symm : VC D N N' →ₗ[ℂ] VC D N N') = mulV D 1 (1 - γ) :=
    LinearMap.ext fun z => by rw [mulV_sub_right, mulV_one]; rfl
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := exists_sol (n := N) (k := N') (g := γ.det) (w := D.host.conj (1 - γ).det) hN
    ((map_ne_zero _).2 hdet) (by
      rw [conj_conj, mul_assoc, ← det_adj, adj_one_sub, ← Matrix.det_mul, Matrix.mul_sub, hu, Matrix.mul_one,
        ← neg_sub γ 1, Matrix.det_neg, Fintype.card_fin])
  simp only [embT_conj, Complex.norm_conj] at hy2 hy3
  obtain ⟨y₁, c, a1, a2, a3⟩ := present hy
  obtain ⟨i0, i1⟩ := (GlobalTheory.ThetaLatIndex.theta_lattice_index D cc δ hc N N').2 L (sd_of_moves hL)
  have key := const hc (klat _ hL (moves_one D N')) u
    (hf_unitary _ (by rw [adj_one, Matrix.one_mul]) (by rw [adj_adj, hu']))
    (hmov γA 1 γ 1 L _ hr (isRat_one D N') hL (moves_one D N')) hdet
    (by rw [hid, GlobalTheory.TwoSidedDet.det_mulV]; simp)
    (by
      obtain ⟨m₁, h₁, g₁⟩ := hden 1 (1 - γ)⁻¹
      obtain ⟨m₂, h₂, g₂⟩ := hden 1 ((1 - γ)⁻¹ * γ)
      have e : ∀ x : VC D N N', u.symm ((m₁ * m₂) • mulV D 1 (1 - γ)⁻¹ x) =
          (m₁ * m₂) • mulV D 1 ((1 - γ)⁻¹ * γ) x := by
        intro x
        rw [map_nsmul, us, mulV_mulV, Matrix.one_mul]
      refine ⟨m₁ * m₂, Nat.mul_pos h₁ h₂, fun x hx => ⟨(m₁ * m₂) • mulV D 1 (1 - γ)⁻¹ x, ?_, ?_, ?_⟩⟩
      · rw [mul_comm, mul_smul]; exact nsmul_mem (g₁ x hx) _
      · rw [e, mul_smul]; exact nsmul_mem (g₂ x hx) _
      · have h1 : (1 - γ)⁻¹ - (1 - γ)⁻¹ * γ = 1 := by
          have := Matrix.nonsing_inv_mul (1 - γ) (Ne.isUnit hdet)
          rwa [Matrix.mul_sub, Matrix.mul_one] at this
        rw [e, ← smul_sub, ← mulV_sub_right, h1, mulV_one])
    (scal_comm 1 (adj D γ)) i1 i0 (ev_idx i0) a1 a2 a3 hy3 he
  have hp : pull D (tor0 D cc δ) γ 1 e0 = _ :=
    (show pull D (tor0 D cc δ) γ 1 e0 = fun z => e0 (u.symm z) by rw [pull_eq, adj_one]; rfl).trans key
  have hy4 : ∏ τ, ((‖embT D τ (1 - γ).det‖ : ℂ) / embT D τ (1 - γ).det) ^ N' =
      ∏ τ, (embT D τ y / (‖embT D τ y‖ : ℂ)) ^ (-(N' : ℤ)) := by
    simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib]
    rw [← hy2, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← inv_pow, inv_div, phase_conj ((map_ne_zero _).2 hdet)]
  obtain ⟨e, e1, e2, e3⟩ := exists_idem D
  rw [vac e1 e2 e3 hc hN he W (prin_eq hr hy hy1) (one_eq N') hL (moves_one D N'), hp, chi_split e1 e3 _ hy a1 a2 a3,
    scalar_id (k := -(N' : ℤ)) (phase_ne hy) (sq_phase hy hy1) (fun τ => by rw [ha τ]; ring) (sN_sq _ _ _) W.ep_pm.2,
    hy4, idx_std, sgn_one]
  funext z
  simp only [map_one, Units.val_one, one_zpow, one_pow, one_mul, Pi.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.OddRank
