-- Prove2me | solution 1 for GlobalTheory.CellRed.relevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:56:53.623485+00:00
-- url     : https://prove2.me/submissions/4d6463e5-b423-4fbf-b6f7-08c4657550ac

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_58.hex_28.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_Bm_diag
import Theorems.hex_65.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_Bm_upper
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ell_eq
import Theorems.hex_8c.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_expand
import Theorems.hex_c5.hex_b2.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_partner_spec
import Theorems.hex_aa.hex_ba.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_scal_ne
import Theorems.hex_02.hex_3c.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_zhat_eq
import Theorems.hex_b1.hex_b5.Thm_Formalism_FourierDecayAlt_P_Dx1_partner_spec
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_78.hex_34.Thm_GlobalTheory_ThA_OrbSq_ptMat_sw
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
open GlobalTheory.ThA.OrbSq P.Dx1.Rel
namespace GlobalTheory.CellRed
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {γ : MatKR k r}
    (hγ : γ ∈ UH (Hpk k r)) {q : Point ℂ (r + 1)} (hZ : ZhatO k r z z' γ = ptMat q) (c : ℝ) :
    ∀ a ∈ RStab k r γ, psi k r z c a = psi k r z' c (γ⁻¹ * a * γ) := by
  rintro ρ ⟨hρN, hρ'N⟩
  have hp := isLocPt_sw q
  rw [← ptMat_sw] at hZ
  generalize sw q.1 = p at hp hZ
  have hU := unit_det hγ
  have hcomm : γ * (γ⁻¹ * ρ * γ) = ρ * γ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hU, Matrix.one_mul]
  set ρ' := γ⁻¹ * ρ * γ with hρ'
  set B := Bm k r z ρ with hBdef
  set A := Bm k r z' ρ' with hAdef
  have hB := expand z hz ρ hρN
  have hA := expand z' hz' ρ' hρ'N
  have hunit : ρᴴ * Hpk k r * ρ = Hpk k r := hρN.1
  have key : Bᴴ * Zhat k r z z' γ * A = Zhat k r z z' γ := by
    rw [zhat_eq]
    set F := P.Dx1.Rel.Fm k r z
    set F' := P.Dx1.Rel.Fm k r z'
    calc Bᴴ * (Fᴴ * Hpk k r * γ * F') * A = (F * B)ᴴ * (Hpk k r * (γ * (F' * A))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (ρ * F)ᴴ * (Hpk k r * (γ * (ρ' * F'))) := by rw [hB, hA]
      _ = Fᴴ * ((ρᴴ * Hpk k r * ρ) * (γ * F')) := by
          rw [← Matrix.mul_assoc γ ρ' F', hcomm]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Fᴴ * Hpk k r * γ * F' := by rw [hunit]; simp only [Matrix.mul_assoc]
  have hsz : D.ptSize p = r + 1 := hp.2
  have hPlt : ∀ a : Fin (r + 1), D.ptPartner p a.val < r + 1 := fun a => by
    have := (partner_spec p a.val (by omega)).1; omega
  let P : Fin (r + 1) → Fin (r + 1) := fun a => ⟨D.ptPartner p a.val, hPlt a⟩
  let t : Fin (r + 1) → ℂ := fun a => D.ptScal p a.val
  have hP : ∀ a, P (P a) = a := fun a => Fin.ext (partner_spec p a.val (by omega)).2.1
  have ht : ∀ a, t a ≠ 0 := fun a => scal_ne p hp.1 a.val (by omega)
  have hblk : ∀ b : Fin r, ((P b.succ).val + 1 = (P b.castSucc).val ∧ t b.succ = t b.castSucc) ∨
      P b.castSucc < P b.succ := by
    intro b
    rcases block p b.val (by omega) with h | h
    · left; exact h
    · right; exact h
  have hZP : D.ptMatN p (r + 1) = Matrix.of fun i a => if i = P a then t a else 0 := by
    ext i a
    simp only [D.ptMatN, Matrix.of_apply]
    rw [(partner_spec p a.val (by omega)).2.2 i.val]
    simp only [P, t, Fin.ext_iff]
  set S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.diagonal fun b => (-1 : ℂ) ^ (r - b.val) with hS
  have hZS : D.ptMatN p (r + 1) = Zhat k r z z' γ * S := by
    ext a b
    rw [← hZ, hS, Matrix.mul_diagonal, ZhatO, mul_comm]
  have hSS : S * S = 1 := by
    rw [hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    rw [← mul_pow]; simp
  have ent : ∀ i j, (S * A * S) i j = (-1 : ℂ) ^ (r - i.val) * A i j * (-1 : ℂ) ^ (r - j.val) := fun i j => by
    rw [hS, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hcore := core r P hP t ht hblk (S * A * S) B
    (fun i j h => by rw [ent, hAdef, Bm_upper z' ρ' hρ'N i j h]; simp)
    (fun i => by rw [ent, hAdef, Bm_diag z' ρ' hρ'N i, mul_one, ← mul_pow]; simp)
    (Bm_upper z ρ hρN) (by
      rw [← hZP, hZS]
      calc Bᴴ * (Zhat k r z z' γ * S) * (S * A * S) = Bᴴ * Zhat k r z z' γ * (S * S) * A * S := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSS, Matrix.mul_one, key])
  have hneg : ∑ b : Fin r, (S * A * S) b.castSucc b.succ = -∑ b : Fin r, A b.castSucc b.succ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : r - b.castSucc.val = (r - b.succ.val) + 1 := by
      have := b.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have e2 : (-1 : ℂ) ^ (r - b.succ.val) * (-1 : ℂ) ^ (r - b.succ.val) = 1 := by rw [← mul_pow]; simp
    rw [ent, e, pow_succ]
    linear_combination (-A b.castSucc b.succ) * e2
  rw [hneg, neg_inj] at hcore
  unfold psi
  rw [ell_eq, ell_eq, ← hBdef, ← hAdef, hcore]
  congr 3
  simp [Complex.mul_re, Complex.conj_re]
end GlobalTheory.CellRed
