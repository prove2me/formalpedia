-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.Dr1_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:08:36.563271+00:00
-- url     : https://prove2.me/submissions/e8e92827-7d74-4163-8f00-31fc408cd770

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_aa.hex_20.Thm_GlobalTheory_LoopV_Cong_hT_comb_left
import Theorems.hex_01.hex_f0.Thm_GlobalTheory_LoopV_Cong_frame_cast
import Theorems.hex_cf.hex_de.Thm_GlobalTheory_LoopV_Cong_frame_last
import Theorems.hex_23.hex_e7.Thm_GlobalTheory_LoopV_Cong_gram_self
import Theorems.hex_4e.hex_17.Thm_GlobalTheory_LoopV_Cong_gramM_apply
import Theorems.hex_6d.hex_e7.Thm_GlobalTheory_LoopV_Cong_Dr1_eq
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_LoopV_Cong_gramM_det
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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


section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.Cong
section Mat
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]
end Mat
section Int
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
end Int
section Iso
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
end Iso
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T T' : E}
private lemma cancel_lemma {N : Type} [Fintype N] [DecidableEq N] {Mx : Matrix N N E} (hM : Mx.det ≠ 0)
    {w w' : N → E} (h : Mx *ᵥ w = Mx *ᵥ w') : w = w' := by
  have hU : IsUnit Mx.det := isUnit_iff_ne_zero.mpr hM
  have h1 := congrArg (fun t => Mx⁻¹ *ᵥ t) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU] using h1
end Lat
section Det
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Det
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LoopV.Cong
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution {T' : ℕ} (F : LFlag S r T) (F' : LFlag S r (T' : E)) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hpos : ∀ x ∈ orth S (Xplus F), x ∉ Xsp F → 0 < (τ (S.hT x x)).re) (hG : Gval F F' ≠ 0) :
    Dr1 F F' ≠ 0 := by
  intro hD0
  have hZ0 : (ZhatL F F').det = 0 := by rw [← Dr1_eq]; exact hD0
  obtain ⟨w, hw0, hZw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZ0
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ b, w b • frame F' b := ⟨_, rfl⟩
  have hperp : ∀ c, S.hT (frame F c) y = 0 := by
    intro c
    rw [hy, map_sum]
    simp only [map_smul, smul_eq_mul]
    have h1 := congrFun hZw c
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
    rfl
  have hΓdet : (gramM F F').det ≠ 0 := by
    rw [gramM_det]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hG
  have hindep : ∀ s : Fin (r + 1) ⊕ Fin (r + 1) → E,
      ∑ p, s p • Sum.elim (frame F) (frame F') p = 0 → s = 0 := by
    intro s hs
    have h1 : gramM F F' *ᵥ s = gramM F F' *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext p
      have h2 := congrArg (S.hT (Sum.elim (frame F) (frame F') p)) hs
      rw [map_sum, map_zero] at h2
      simp only [map_smul, smul_eq_mul] at h2
      rw [Pi.zero_apply, ← h2]
      simp only [Matrix.mulVec, dotProduct, gramM_apply]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    exact cancel_lemma hΓdet h1
  have hyX : y ∈ orth S (Xplus F) := by
    have hle : Xplus F ≤ LinearMap.ker (S.hT.flip y) := by
      show F.fl.X ⊔ Submodule.span E {F.fl.z} ≤ _
      refine sup_le ?_ ?_
      · show Submodule.span E (Set.range F.fl.e) ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        show S.hT (F.fl.e i) y = 0
        rw [← frame_cast]; exact hperp _
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        show S.hT F.fl.z y = 0
        rw [← frame_last]; exact hperp _
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
    intro x hx
    exact hle hx
  by_cases hyin : y ∈ Xsp F
  · obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp (show y ∈ Submodule.span E (Set.range F.fl.e) from hyin)
    have hs := hindep (Sum.elim (Fin.snoc (α := fun _ => E) t 0) (-w)) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_smul,
        add_zero, frame_cast, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ht, hy]
      exact add_neg_cancel _)
    apply hw0
    funext b
    have h1 := congrFun hs (Sum.inr b)
    simpa using h1
  · have hp := hpos y hyX hyin
    have hyy : S.hT y y = star (w (Fin.last r)) * w (Fin.last r) * -(T' : E) := by
      have h1 : ∀ b, S.hT (frame F' b) y = w b * (if b = Fin.last r then -(T' : E) else 0) := by
        intro b
        rw [hy, map_sum]
        simp only [map_smul, smul_eq_mul, gram_self, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · simp
      have e : S.hT (∑ b, w b • frame F' b) y = star w ⬝ᵥ fun p => S.hT (frame F' p) y := hT_comb_left _ _ _
      rw [show S.hT y y = S.hT (∑ b, w b • frame F' b) y by rw [← hy], e]
      simp only [dotProduct, Pi.star_apply, h1]
      rw [Finset.sum_eq_single (Fin.last r)]
      · rw [if_pos rfl]; ring
      · intro c _ hc; simp [hc]
      · simp
    rw [hyy, map_mul, map_mul, hτ, map_neg, map_natCast] at hp
    have h2 : (starRingEnd ℂ (τ (w (Fin.last r))) * τ (w (Fin.last r)) * -(T' : ℂ)).re =
        -(T' : ℝ) * Complex.normSq (τ (w (Fin.last r))) := by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj]
      simp [Complex.ofReal_mul]
      ring
    rw [h2] at hp
    have h3 : 0 ≤ (T' : ℝ) * Complex.normSq (τ (w (Fin.last r))) :=
      mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    linarith
end GlobalTheory.LoopV.Cong
