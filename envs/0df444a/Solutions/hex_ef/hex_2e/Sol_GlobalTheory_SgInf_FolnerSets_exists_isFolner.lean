-- Prove2me | solution 1 for GlobalTheory.SgInf.FolnerSets.exists_isFolner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:30.43478+00:00
-- url     : https://prove2.me/submissions/c9ee27c3-c283-4f0b-ad86-ddbf99242142

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
import Theorems.hex_9d.hex_31.Thm_GlobalTheory_SgInf_FolnerSets_entry_le
import Theorems.hex_24.hex_65.Thm_GlobalTheory_SgInf_FolnerSets_sn_le
import Theorems.hex_cb.hex_50.Thm_GlobalTheory_SgInf_FolnerSets_sn_sub_le
import Theorems.hex_a2.hex_32.Thm_GlobalTheory_SgInf_FolnerSets_sn_one_le
import Theorems.hex_df.hex_b3.Thm_GlobalTheory_SgInf_FolnerSets_dd_nonneg
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_SgInf_FolnerSets_sn_mul_le
import Theorems.hex_b6.hex_81.Thm_GlobalTheory_SgInf_FolnerSets_exists_bound
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_SgInf_FolnerSets_isUnit_det_of_mem
import Theorems.hex_93.hex_76.Thm_GlobalTheory_SgInf_FolnerSets_mem_iff_cj
import Theorems.hex_58.hex_3d.Thm_GlobalTheory_SgInf_FolnerSets_isHaarOn_map_cj
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_SgInf_FolnerSets_isOpen_U
import Theorems.hex_50.hex_ee.Thm_GlobalTheory_SgInf_FolnerSets_measurableSet_AA
import Theorems.hex_64.hex_7f.Thm_GlobalTheory_SgInf_FolnerSets_AA_mono
import Theorems.hex_a0.hex_50.Thm_GlobalTheory_SgInf_FolnerSets_AA_bound
import Theorems.hex_fe.hex_60.Thm_GlobalTheory_SgInf_FolnerSets_lmulM_mem_AA
import Theorems.hex_94.hex_79.Thm_GlobalTheory_SgInf_FolnerSets_tendsto_AA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FormalDegreeHaarQuotient_isUnit_det_of_mem
import Theorems.hex_6e.hex_6f.Thm_GlobalTheory_T_besselRootDilation_normalizes_contracts_unipotent
import Theorems.hex_81.hex_12.Thm_GlobalTheory_T_bessel_subgroups_closed_unitaryW_compact
import Theorems.hex_87.hex_57.Thm_GlobalTheory_T_closedSubgroupBesselUnitary_haar_unique
import Theorems.hex_dc.hex_5c.Thm_GlobalTheory_T_closedSubgroupBessel_haar_finite_compact_pos_open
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FolnerSets
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μS : Measure (Mt k r)), inWb k r z → 0 < Tz k r z → IsHaarOn (Sset k r z) μS → ∃ Om : ℕ → Set (Mt k r), IsFolner (Sset k r z) μS Om := by
  intro k r z μ hz hT hμ
  obtain ⟨-, hN, hH, hS, hHc⟩ := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z hz hT
  obtain ⟨hd1, hd2⟩ := GlobalTheory.T.besselRootDilation_normalizes_contracts_unipotent k r z hz
  obtain ⟨hfin, hpos⟩ := GlobalTheory.T.closedSubgroupBessel_haar_finite_compact_pos_open k r _ μ hS hμ
  obtain ⟨M, hM0, hM⟩ := exists_bound hHc
  set a : ℕ → Mat k r := fun j => dil k r ((j : ℝ) + 1) with ha
  have hτ : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  have hu : ∀ j, IsUnit (a j).det := fun j => isUnit_det_of_mem (hd1 _ (hτ j)).1
  have hab : ∀ j, a j * (a j)⁻¹ = 1 := fun j => Matrix.mul_nonsing_inv _ (hu j)
  have hba : ∀ j, (a j)⁻¹ * a j = 1 := fun j => Matrix.nonsing_inv_mul _ (hu j)
  have hc1 : ∀ j, ∀ h ∈ UWset k r z, a j * h = h * a j := fun j => (hd1 _ (hτ j)).2.1
  have hc2 : ∀ j, ∀ h ∈ UWset k r z, (a j)⁻¹ * h = h * (a j)⁻¹ := fun j h hh => by
    calc (a j)⁻¹ * h = (a j)⁻¹ * (h * a j) * (a j)⁻¹ := by simp only [mul_assoc, hab, mul_one]
      _ = _ := by rw [← hc1 j h hh, ← mul_assoc, hba, one_mul]
  have e1 : ∀ j, ∀ h ∈ UWset k r z, ∀ m, a j * (h * m) * (a j)⁻¹ = h * (a j * m * (a j)⁻¹) :=
    fun j h hh m => by rw [← mul_assoc, hc1 j h hh]; simp only [mul_assoc]
  have e2 : ∀ j, ∀ h ∈ UWset k r z, ∀ m, (a j)⁻¹ * (h * m) * a j = h * ((a j)⁻¹ * m * a j) :=
    fun j h hh m => by rw [← mul_assoc, hc2 j h hh]; simp only [mul_assoc]
  have h1 : ∀ j, ∀ s ∈ Sset k r z, a j * s * (a j)⁻¹ ∈ Sset k r z := by
    rintro j s ⟨h, hh, m, hm, rfl⟩
    exact ⟨h, hh, _, ((hd1 _ (hτ j)).2.2 m hm).1, e1 j h hh m⟩
  have h2 : ∀ j, ∀ s ∈ Sset k r z, (a j)⁻¹ * s * a j ∈ Sset k r z := by
    rintro j s ⟨h, hh, m, hm, rfl⟩
    exact ⟨h, hh, _, ((hd1 _ (hτ j)).2.2 m hm).2, e2 j h hh m⟩
  set ψ : ℕ → Mt k r ≃ₜ Mt k r := fun j => cj (a j) (a j)⁻¹ (hab j) (hba j) with hψ
  have hψm : ∀ j, Measurable (ψ j) := fun j => (ψ j).continuous.measurable
  choose c hc0 hct hc using fun j => GlobalTheory.T.closedSubgroupBesselUnitary_haar_unique k r _ μ _ hS hμ
    (isHaarOn_map_cj hS.2.1 hμ (hab j) (hba j) (h1 j) (h2 j))
  have hmeas : ∀ j t, μ (ψ j ⁻¹' AA (Sset k r z) (UWset k r z) t) =
      c j * μ (AA (Sset k r z) (UWset k r z) t) := fun j t => by
    rw [← Measure.map_apply (hψm j) (measurableSet_AA hS.2.1 _ t), hc j]; rfl
  have hA0 : 0 < μ (AA (Sset k r z) (UWset k r z) 2) := by
    have hU := hpos _ (isOpen_U (UWset k r z) 2) ⟨(1 : Mat k r), ⟨1, hH.2.2.1, by
      show sn ((1 : Mat k r) * 1) < 2
      rw [one_mul]; linarith [sn_one_le (k := k) (r := r)]⟩, hS.2.2.1⟩
    rw [AA, Set.inter_comm, measure_inter_conull' ]
    · exact hU
    · exact measure_mono_null (fun x hx => hx.2) hμ.2.2.1
  have hAt : μ (AA (Sset k r z) (UWset k r z) 2) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
      (hfin _ (isCompact_closedBall (0 : Mt k r) (dd k r * M * 2)))
    exact mem_closedBall_zero_iff.2 (AA_bound hH hM hx)
  refine ⟨fun j => ψ j ⁻¹' AA (Sset k r z) (UWset k r z) 2, fun j => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hψm j (measurableSet_AA hS.2.1 _ _)
  · exact fun x hx => (mem_iff_cj (hab j) (hba j) (h1 j) (h2 j) x).1 hx.1
  · refine isBounded_iff_forall_norm_le.2
      ⟨dd k r * (dd k r * sn (a j) * (dd k r * M * 2)) * sn (a j)⁻¹, fun x hx => ?_⟩
    have hb := sn_mul_le (sn_mul_le (le_refl (sn (a j))) (AA_bound hH hM hx)) (le_refl (sn (a j)⁻¹))
    have : a j * Matrix.of (ψ j x) * (a j)⁻¹ = Matrix.of x := (ψ j).left_inv x
    rw [this] at hb
    exact hb
  · rw [hmeas]; exact ENNReal.mul_pos (hc0 j).ne' hA0.ne'
  · rw [hmeas]; exact ENNReal.mul_lt_top (hct j) hAt
  intro C hC hCS
  obtain ⟨K, hK0, hK⟩ := exists_bound hC
  have hd := dd_nonneg (k := k) (r := r)
  set L : ℝ := dd k r * (dd k r * (dd k r * M * (dd k r * M * K + 1)) * M) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨fun j => ψ j ⁻¹' AA (Sset k r z) (UWset k r z) (2 / (1 + L * ((j : ℝ) + 1)⁻¹)),
    fun j => ⟨hψm j (measurableSet_AA hS.2.1 _ _), ?_, ?_⟩, ?_⟩
  · refine Set.preimage_mono (AA_mono _ _ ?_)
    have : 0 ≤ L * ((j : ℝ) + 1)⁻¹ := by positivity
    exact div_le_self (by norm_num) (by linarith)
  · intro s hs x hx
    obtain ⟨h, hh, m, hm, rfl⟩ := hCS hs
    have hmb : sn (m - 1) ≤ dd k r * M * K + 1 := by
      have : m = h⁻¹ * (h * m) := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_mem (hH.1 hh)), one_mul]
      have hb := sn_mul_le (hM _ (hH.2.2.2.2 _ hh)) (hK _ hs)
      rw [← this] at hb
      linarith [sn_sub_le m 1, sn_one_le (k := k) (r := r)]
    have hm' : sn ((a j)⁻¹ * m * a j - 1) ≤ ((j : ℝ) + 1)⁻¹ * (dd k r * M * K + 1) := by
      refine sn_le (by positivity) fun p q => (hd2 _ (by simp) m hm p q).trans ?_
      exact mul_le_mul_of_nonneg_left ((entry_le _ p q).trans hmb) (by positivity)
    have hmem := lmulM_mem_AA hS hH hM hx hh hm' (e2 j h hh m ▸ h2 j _ (hCS hs))
    have e : ψ j (lmulM (h * m) x) = lmulM (h * ((a j)⁻¹ * m * a j)) (ψ j x) := by
      rw [← e2 j h hh m]
      show (a j)⁻¹ * (h * m * Matrix.of x) * a j =
        (a j)⁻¹ * (h * m) * a j * ((a j)⁻¹ * Matrix.of x * a j)
      simp only [mul_assoc]
      rw [← mul_assoc (a j) (a j)⁻¹, hab, one_mul]
    have et : 2 / (1 + L * ((j : ℝ) + 1)⁻¹) * (1 + dd k r * (dd k r * (dd k r * M *
        (((j : ℝ) + 1)⁻¹ * (dd k r * M * K + 1))) * M)) = 2 := by
      have : dd k r * (dd k r * (dd k r * M * (((j : ℝ) + 1)⁻¹ * (dd k r * M * K + 1))) * M) =
          L * ((j : ℝ) + 1)⁻¹ := by rw [hL]; ring
      rw [this]
      exact div_mul_cancel₀ _ (by positivity)
    rw [et, ← e] at hmem
    exact hmem
  · have := ENNReal.Tendsto.div_const (tendsto_AA (Sset k r z) (UWset k r z) μ hL0)
      (b := μ (AA (Sset k r z) (UWset k r z) 2)) (Or.inr hA0.ne')
    rw [ENNReal.div_self hA0.ne' hAt.ne] at this
    refine this.congr fun j => ?_
    rw [hmeas, hmeas, ENNReal.mul_div_mul_left _ _ (hc0 j).ne' (hct j).ne]
end GlobalTheory.SgInf.FolnerSets
