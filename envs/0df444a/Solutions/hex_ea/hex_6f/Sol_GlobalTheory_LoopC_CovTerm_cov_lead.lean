-- Prove2me | solution 1 for GlobalTheory.LoopC.CovTerm.cov_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:29.252447+00:00
-- url     : https://prove2.me/submissions/82071951-b854-4c81-94a7-4018fe784df4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Theorems.hex_1b.hex_c3.Thm_GlobalTheory_LoopC_CovTerm_one_le_prod0
import Theorems.hex_34.hex_68.Thm_GlobalTheory_LoopC_CovTerm_one_le_maxOneMulMaxOneInv
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_LoopC_CovTerm_minor_pt_le
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_LoopC_CovTerm_entIn_mul
import Theorems.hex_bb.hex_e6.Thm_GlobalTheory_LoopC_CovTerm_entIn_inv
import Theorems.hex_4d.hex_7e.Thm_GlobalTheory_LoopC_CovTerm_leadMinor_cell
import Theorems.hex_c5.hex_41.Thm_GlobalTheory_LoopC_CovTerm_upUni_mul
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_CovTerm_reduce_up
import Theorems.hex_95.hex_51.Thm_GlobalTheory_LoopC_CovTerm_one_le_PiZ
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_LoopC_CovTerm_prod_maxOneMulMaxOneInv_leadingMinors_le_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_86.hex_7d.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_minorBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_64.Thm_Formalism_MainNotions_S_Bridge_leadMinor_cell
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_LoopV_Cell_conj_sub_one
import Theorems.hex_ec.hex_06.Thm_GlobalTheory_LoopV_Cell_stab_cell
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LoopV_Cell_up_det
import Theorems.hex_c4.hex_38.Thm_GlobalTheory_LoopV_Cell_up_tri
import Theorems.hex_1a.hex_60.Thm_GlobalTheory_LoopV_Cov_covolume_congruence_stabiliser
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
open GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {ι : Type} [Fintype ι] (τ : ι → (K →+* ℂ))
namespace GlobalTheory.LoopC.CovTerm
theorem _root_.solution [StarRing K] (L U : Matrix (Fin N) (Fin N) K) (p : Point K N) (I : Ideal (𝓞 K)) (ρ : ℝ)
    (hs : ∀ v a, τ v (star a) = starRingEnd ℂ (τ v a))
    (hw : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w)
    (hr : finrank ℚ K = 2 * Fintype.card ι) (hL : IsLoUni L) (hU : IsUpUni U)
    (hZ : EntIn ⊤ (L * ptMat p * U)) (hI : I ≠ ⊥) (h1 : 1 ≤ ρ)
    (hρ : ∀ x : K, ∃ o : 𝓞 K, ∀ v, ‖τ v (x + o)‖ ≤ ρ)
    (hN : ∀ o : 𝓞 K, o ≠ 0 → 1 ≤ ∏ v, ‖τ v o‖) :
    ∃ Ω : Set (ι → roots (ptMat p) → ℂ), MeasurableSet Ω ∧ MeasureTheory.volume Ω ≤
      ENNReal.ofReal ((|(NumberField.discr K : ℝ)| ^ (1 / 2 : ℝ) * (4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) *
        ((4 ^ N * (N.factorial : ℝ) ^ 2 * ρ ^ (2 * N)) ^ Fintype.card ι * PiZ τ (L * ptMat p * U) ^ 2) ^ 4 *
        (Ideal.absNorm I : ℝ) * (N.factorial : ℝ) ^ (2 * Fintype.card ι)) ^ (N ^ 2)) ∧
      ∀ c : ι → roots (ptMat p) → ℂ, ∃ a ∈ stabU (L * ptMat p * U), EntIn I (a - 1) ∧
        (fun v (q : roots (ptMat p)) => ((U * a * U⁻¹).map (τ v) * ofRoots (roots (ptMat p)) (c v) :
          Matrix (Fin N) (Fin N) ℂ) q.1.1 q.1.2) ∈ Ω := by
  obtain ⟨B, hB, hBi, hBb⟩ := reduce_up τ h1 hρ hU
  have hLt : IsUpUni Lᵀ := fun i j => ⟨(hL j i).1, fun h => (hL j i).2 h.symm⟩
  obtain ⟨A, hA, hAi, hAb⟩ := reduce_up τ h1 hρ hLt
  have hL' : IsLoUni (Aᵀ * L) := by
    intro i j
    have := upUni_mul hLt hA j i
    rw [← Matrix.transpose_apply (Lᵀ * A) i j, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    exact ⟨this.1, fun h => this.2 h.symm⟩
  have hLb : ∀ v i j, ‖τ v ((Aᵀ * L) i j)‖ ≤ ρ := by
    intro v i j
    have := hAb v j i
    rwa [← Matrix.transpose_apply (Lᵀ * A) i j, Matrix.transpose_mul, Matrix.transpose_transpose] at this
  have hU' := upUni_mul hU hB
  set κ : ℝ := 4 ^ N * (N.factorial : ℝ) ^ 2 * ρ ^ (2 * N) with hκ
  have hκ1 : 1 ≤ κ := by
    have : (1 : ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_ <;>
      apply one_le_pow₀ <;> first | assumption | norm_num
  have hZ' : EntIn ⊤ (Aᵀ * L * ptMat p * (U * B)) := by
    have := entIn_mul (A := Aᵀ) (fun i j => hAi j i) hZ hBi
    simpa only [Matrix.mul_assoc] using this
  obtain ⟨Ω, hm, hv, hc⟩ := Cov.covolume_congruence_stabiliser K ι τ N (Aᵀ * L) (U * B) p I
    (κ ^ Fintype.card ι * PiZ τ (L * ptMat p * U) ^ 2)
    (fun v => κ * ∏ l ∈ Finset.range N, gg2 ‖τ v (leadMinorE (ptMat p) (l + 1))‖) hs hw hr hL' hU' hZ' hI
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ1) (one_le_pow₀ (one_le_PiZ τ _)))
    (fun t J J' v => by
      have := Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.minorBound N ((Aᵀ * L).map (τ v)) ((ptMat p).map (τ v))
        ((U * B).map (τ v)) ρ _ h1 (hLb v) (hBb v) (minor_pt_le (τ v) p) t J J'
      rw [← Matrix.map_mul, ← Matrix.map_mul] at this
      rw [RingHom.map_det]
      exact this)
    (by
      have h2 := prod_maxOneMulMaxOneInv_leadingMinors_le_sq τ hN hZ
      simp only [leadMinor_cell hL hU] at h2
      rw [Finset.prod_congr rfl fun v _ => max_eq_right (one_le_mul_of_one_le_of_one_le hκ1
        (one_le_prod0 fun l _ => one_le_maxOneMulMaxOneInv _)), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      exact mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨Ω, hm, hv, fun c => ?_⟩
  obtain ⟨a, ha, hai, hΩ⟩ := hc c
  have hBd : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (up_tri hB), Finset.prod_eq_one fun i _ => (hB i i).2 rfl]
  have e : U * (B * a * B⁻¹) * U⁻¹ = U * B * a * (U * B)⁻¹ := by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  refine ⟨B * a * B⁻¹, ?_, ?_, ?_⟩
  · rw [(stab_cell K N L U p hL hU).1, e, ← (stab_cell K N _ _ p hL' hU').1]
    exact ha
  · rw [← conj_sub_one (up_det hB)]
    exact entIn_mul hBi hai (entIn_inv hBi hBd)
  · rw [e]; exact hΩ
end GlobalTheory.LoopC.CovTerm
