-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.dFrame_mMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:29:44.882113+00:00
-- url     : https://prove2.me/submissions/e4bec9c7-6575-468b-a0fa-595dcedfa09d

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_13.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBM_zhat_mMap
import Theorems.hex_ea.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_mulVec_lift
import Theorems.hex_61.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_inv
import Theorems.hex_32.hex_29.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_smul
import Theorems.hex_b0.hex_f7.Thm_Formalism_FourierDecayAlt_P_PBM_herm_lift
import Theorems.hex_7a.hex_29.Thm_Formalism_FourierDecayAlt_P_PBM_prW_lift
import Theorems.hex_60.hex_63.Thm_Formalism_FourierDecayAlt_P_PBM_prW_smul
import Theorems.hex_dc.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBM_lowV_liftVec
import Theorems.hex_f1.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBM_det_extendOne
import Theorems.hex_9f.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBM_adjugate_block_single_last_column
import Theorems.hex_cf.hex_08.Thm_Formalism_FourierDecayAlt_P_PBM_adjugate_block_single_last_line
import Theorems.hex_3e.hex_0e.Thm_Formalism_FourierDecayAlt_P_PBM_eI_eB
import Theorems.hex_b0.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBM_orth_lift
import Theorems.hex_d0.hex_5c.Thm_Formalism_FourierDecayAlt_P_PBM_fvec_last
import Theorems.hex_4b.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBM_fvec_low
import Theorems.hex_41.hex_76.Thm_Formalism_FourierDecayAlt_P_PBM_adj_one
import Theorems.hex_72.hex_14.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_lift
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_74.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_lift
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_6b.hex_3e.Thm_Formalism_FourierDecayAlt_P_B2x7_liftVec_smul
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_2b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_last
import Theorems.hex_84.hex_eb.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_smul
import Theorems.hex_f3.hex_c2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_last
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_c4.hex_d2.Thm_PI_QnLevBasicsW_herm_lift
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (S : B.RealPlaceData k (j + 0) Wp Wq) (S0 : B.RealPlaceData k 0 Wp Wq)
    (hz : S.z = liftVec k j 0 S0.z) (hz' : S.z' = liftVec k j 0 S0.z')
    (ν0 : Fin (2 * 0 + k + 1) → ℂ) (m0 : B.Mat k 0) (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : IsUnit Z.det)
    (γ0 : B.Mat k 0) (hγ0 : IsUnit γ0.det) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hZ0 : Zhat k 0 S0.z S0.z' γ0 = Matrix.of fun _ _ => ζ) (hD : D.IsDFrame S0 ν0 m0 γ0) :
    D.IsDFrame S (liftVec k j 0 ν0) (ιLev k j 0 m0) (mMap k j 0 Z γ0) := by
  have hZh : Zhat k (j + 0) S.z S.z' (mMap k j 0 Z γ0) =
      Matrix.reindex (Ux3.eC j 0) (Ux3.eC j 0) (Matrix.fromBlocks Z 0 0 (Matrix.of fun _ _ => ζ)) := by
    rw [zhat_mMap S.z S.z' S.z_mem S.z'_mem, hz, hz', lowV_liftVec, lowV_liftVec, hZ0]
  have hdet : (Zhat k (j + 0) S.z S.z' (mMap k j 0 Z γ0)).det = Z.det * ζ := by rw [hZh, det_extendOne]
  have hdet0 : (Zhat k 0 S0.z S0.z' γ0).det = ζ := by rw [hZ0, Matrix.det_unique]; rfl
  have hinv : (mMap k j 0 Z γ0)⁻¹ = mMap k j 0 Zᴴ γ0⁻¹ := mMap_inv Z γ0 hZ hγ0
  have hcofR : D.cofR S (mMap k j 0 Z γ0) = Z.det • (mMap k j 0 Z γ0 *ᵥ S.z') := by
    unfold D.cofR
    rw [hZh, Finset.sum_eq_single (Fin.last (j + 0))]
    · rw [adjugate_block_single_last_column Z ζ hZ hζ, if_pos rfl, fvec_last]
    · intro b _ hb; rw [adjugate_block_single_last_column Z ζ hZ hζ, if_neg hb, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcofL : D.cofL S (mMap k j 0 Z γ0) = star Z.det • S.z := by
    unfold D.cofL
    rw [hZh, Finset.sum_eq_single (Fin.last (j + 0))]
    · rw [adjugate_block_single_last_line Z ζ hZ hζ, if_pos rfl, fvec_last]; rfl
    · intro b _ hb; rw [adjugate_block_single_last_line Z ζ hZ hζ, if_neg hb]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcofR0 : D.cofR S0 γ0 = γ0 *ᵥ S0.z' := by
    unfold D.cofR
    rw [Fintype.sum_eq_single (Fin.last 0) (fun b hb => absurd (Fin.ext (by have := b.isLt; simp)) hb),
      hZ0, adj_one, one_smul, fvec_last]
  have hcofL0 : D.cofL S0 γ0 = S0.z := by
    unfold D.cofL
    rw [Fintype.sum_eq_single (Fin.last 0) (fun b hb => absurd (Fin.ext (by have := b.isLt; simp)) hb),
      hZ0, adj_one, fvec_last]
    simp
  obtain ⟨⟨a0, ha0, h1⟩, ⟨b0, hb0, h2⟩, h3⟩ := hD
  refine ⟨⟨a0, ha0, ?_⟩, ⟨b0, hb0, ?_⟩, ?_⟩
  · rw [hdet, hcofR, hz', mMap_mulVec_lift, hz, prW_smul, prW_lift, ← hcofR0, h1, hdet0, liftVec_smul,
      Dx2.Tower.lev_mulVec_lift, smul_smul]
    congr 1; ring
  · rw [hdet, hcofL, hinv, Matrix.mulVec_smul, hz, mMap_mulVec_lift, hz', prW_smul, prW_lift, ← hcofL0, h2, hdet0,
      liftVec_smul, smul_smul, map_mul]
    congr 1; simp only [Complex.star_def]; ring
  · intro u hu
    have hu1 : ∀ a : Fin j, herm (Hpk k (j + 0)) u (bvec (eB k j 0 (Sum.inl (Sum.inl a)))) = 0 := by
      intro a
      have := (hu ⟨a.val, by omega⟩).1
      rwa [fvec_low _ _ (by simp), eI_eB] at this
    have hu2 : ∀ b : Fin j,
        herm (Hpk k (j + 0)) u (mMap k j 0 Z γ0 *ᵥ bvec (eB k j 0 (Sum.inl (Sum.inl b)))) = 0 := by
      intro b
      have := (hu ⟨b.val, by omega⟩).2
      rwa [fvec_low _ _ (by simp), eI_eB] at this
    have hlift := orth_lift Z hZ γ0 u hu1 hu2
    set u0 := lowV k j 0 u
    have hz0 : herm (Hpk k 0) u0 S0.z = 0 := by
      have := (hu (Fin.last (j + 0))).1
      rwa [fvec_last, hlift, hz, herm_lift] at this
    have hz0' : herm (Hpk k 0) u0 (γ0 *ᵥ S0.z') = 0 := by
      have := (hu (Fin.last (j + 0))).2
      rwa [fvec_last, hlift, hz', mMap_mulVec_lift, herm_lift] at this
    have h3u := h3 u0 (fun a => by
      have ha : a = Fin.last 0 := Fin.ext (by have := a.isLt; simp)
      subst ha; rw [fvec_last, fvec_last]; exact ⟨hz0, hz0'⟩)
    rw [hlift, hinv, mMap_mulVec_lift, hz, hz', prW_lift, prW_lift, h3u, Dx2.Tower.lev_mulVec_lift]
end Formalism.FourierDecayAlt.P.PBM
