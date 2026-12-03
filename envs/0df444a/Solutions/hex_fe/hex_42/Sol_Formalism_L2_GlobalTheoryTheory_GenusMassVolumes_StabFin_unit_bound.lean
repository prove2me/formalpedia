-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.unit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:30:56.639954+00:00
-- url     : https://prove2.me/submissions/2f8d86cd-2028-4cd4-b46c-1029f2a16992

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_c1.hex_8e.Thm_Formalism_BasicNotions_HSpace_frame_of_pos
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution (W : Formalism.BasicNotions.HSpace E) (σ' : E →+* E) (hσ : ∀ a, σ' a = star a)
    (hτs : ∀ τ : E →+* ℂ, ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hW : W.SigOK) (hsig : ∀ τ, W.sig τ = (W.rank, 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Formalism.UG.UJ σ' W.gram, ∀ (τ : E →+* ℂ) i j,
      ‖τ ((u : Matrix (Fin W.rank) (Fin W.rank) E) i j)‖ ≤ B := by
  classical
  have hY : ∀ τ : E →+* ℂ, ∃ Y : Matrix (Fin W.rank) (Fin W.rank) ℂ, IsUnit Y.det ∧
      ∀ y : W.V, ∑ i, ‖(Y.mulVec fun j => τ (W.frame.repr y j)) i‖ ^ 2 = (τ (W.hT y y)).re := by
    intro τ
    have h := hW τ
    rw [hsig τ] at h
    exact W.frame_of_pos τ (hτs τ) h
  choose Y hYu hYs using hY
  let R : (E →+* ℂ) → Fin W.rank → ℝ := fun τ j => Real.sqrt ((τ (W.gram j j)).re)
  let Bt : (E →+* ℂ) → ℝ := fun τ => (∑ k, ∑ l, ‖(Y τ)⁻¹ k l‖) * ∑ j, R τ j
  have hBt : ∀ τ, 0 ≤ Bt τ := fun τ =>
    mul_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
      (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  refine ⟨∑ τ, Bt τ, Finset.sum_nonneg fun τ _ => hBt τ, fun u hu τ i j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun τ _ => hBt τ) (Finset.mem_univ τ))
  set um := (u : Matrix (Fin W.rank) (Fin W.rank) E) with hum
  have hu' : Formalism.UG.cT σ' um * W.gram * um = W.gram := hu
  let v : W.V := ∑ k, um k j • W.frame k
  have hrep : ∀ k, W.frame.repr v k = um k j := by
    intro k; simp only [v, W.frame.repr_sum_self]
  have e1 : W.hT v v = ∑ k, ∑ l, star (um k j) * (um l j * W.gram k l) := by
    simp only [v, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Formalism.BasicNotions.HSpace.gram, starRingEnd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [RingHom.id_apply]; ring
  have e2 : (Formalism.UG.cT σ' um * W.gram * um) j j = ∑ l, ∑ k, σ' (um k j) * W.gram k l * um l j := by
    simp only [Matrix.mul_apply, Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  have hform : W.hT v v = W.gram j j := by
    have h0 := congrFun (congrFun hu' j) j
    rw [e2] at h0
    rw [e1, ← h0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hσ]; ring
  have hsum : ∑ l, ‖((Y τ).mulVec fun k => τ (um k j)) l‖ ^ 2 = (τ (W.gram j j)).re := by
    rw [← hform, ← hYs τ v]
    simp only [hrep]
  set w := (Y τ).mulVec fun k => τ (um k j) with hwdef
  have hw : ∀ l, ‖w l‖ ≤ R τ j := fun l => by
    calc ‖w l‖ = Real.sqrt (‖w l‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R τ j := Real.sqrt_le_sqrt (by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun l => ‖w l‖ ^ 2) (fun l _ => by positivity)
            (Finset.mem_univ l))
  have hzw : (fun k => τ (um k j)) = (Y τ)⁻¹.mulVec w := by
    rw [hwdef, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hYu τ), Matrix.one_mulVec]
  have hi : τ (um i j) = ((Y τ)⁻¹.mulVec w) i := congrFun hzw i
  rw [hi]
  have h1 : ‖((Y τ)⁻¹.mulVec w) i‖ ≤ ∑ l, ‖(Y τ)⁻¹ i l‖ * ‖w l‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_mul_le _ _)
  have h2 : ∑ l, ‖(Y τ)⁻¹ i l‖ * ‖w l‖ ≤ (∑ l, ‖(Y τ)⁻¹ i l‖) * R τ j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hw l) (norm_nonneg _)
  have h3 : (∑ l, ‖(Y τ)⁻¹ i l‖) ≤ ∑ k, ∑ l, ‖(Y τ)⁻¹ k l‖ :=
    Finset.single_le_sum (f := fun k => ∑ l, ‖(Y τ)⁻¹ k l‖)
      (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
  have h4 : R τ j ≤ ∑ j', R τ j' :=
    Finset.single_le_sum (f := R τ) (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  exact h1.trans (h2.trans (mul_le_mul h3 h4 (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)))
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
