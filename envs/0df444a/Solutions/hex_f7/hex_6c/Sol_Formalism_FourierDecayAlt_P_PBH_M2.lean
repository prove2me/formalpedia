-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.M2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:24:39.472333+00:00
-- url     : https://prove2.me/submissions/dc2b28da-5010-4d95-a9b8-606f035f505f

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_aa.hex_95.Thm_Formalism_FourierDecayAlt_P_PBH_qX
import Theorems.hex_af.hex_05.Thm_Formalism_FourierDecayAlt_P_PBH_qE
import Theorems.hex_1a.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBH_qV
import Theorems.hex_2a.hex_07.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_qE__797e151f2fa5
import Theorems.hex_f1.hex_66.Thm_Formalism_FourierDecayAlt_P_PBH_qS
import Theorems.hex_73.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_castSucc_castSucc
import Theorems.hex_b0.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_castSucc_last
import Theorems.hex_92.hex_14.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_last_castSucc
import Theorems.hex_6b.hex_88.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_last_last
import Theorems.hex_aa.hex_31.Thm_Formalism_FourierDecayAlt_P_PBH_W_apply
import Theorems.hex_0b.hex_35.Thm_Formalism_FourierDecayAlt_P_PBH_block_diagonal_inv
import Theorems.hex_50.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBH_block_diagonal_conjTranspose
import Theorems.hex_e6.hex_f2.Thm_Formalism_FourierDecayAlt_P_PBH_det_single_entry_matrix
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ff.hex_5c.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_apply
import Theorems.hex_07.hex_72.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_mul_w_apply
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_00.hex_d9.Thm_Formalism_FourierDecayAlt_P_Ux2_mat_ext_eB
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_e7.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_succ__c2781edb4d2c
import Theorems.hex_ea.hex_6e.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_zero__33471e206491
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (H : Matrix (Fin j) (Fin j) ℂ) (hH : IsUnit H.det) (c : ℂ) (hc : c ≠ 0) (γ : B.Mat k ρ) :
    D.castM (hs' k j ρ) (U.mMap k j (1 + ρ) H (U.mMap k 1 ρ (Matrix.of (Z1 c)) γ)) =
      U.mMap k (j + 1) ρ (U.blk2 H 0 0 (Matrix.of (Z1 c))) γ := by
  have hZ : IsUnit (Matrix.of (Z1 c)).det := by rw [det_single_entry_matrix]; exact Ne.isUnit hc
  have hH' : IsUnit Hᴴ.det := by rw [Matrix.det_conjTranspose]; exact hH.star
  have hZ' : IsUnit (Matrix.of (Z1 c))ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hZ.star
  rw [show U.mMap k (j + 1) ρ (U.blk2 H 0 0 (Matrix.of (Z1 c))) γ =
      U.blk3 0 0 ((U.blk2 H 0 0 (Matrix.of (Z1 c)))ᴴ⁻¹ * G.wMat (j + 1)) 0 γ 0
        (G.wMat (j + 1) * U.blk2 H 0 0 (Matrix.of (Z1 c))) 0 0 from rfl, block_diagonal_conjTranspose, block_diagonal_inv _ _ hH' hZ']
  apply Ux2.mat_ext_eB (k := k) (j := j + 1) (ρ := ρ)
  intro p q
  rw [castM_apply]
  simp only [U.mMap]
  rcases p with ((a | v) | b) <;> rcases q with ((a' | v') | b')
  · cases a using Fin.lastCases <;> cases a' using Fin.lastCases <;> simp only [qE, qX] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
  · cases a using Fin.lastCases <;> simp only [qE, qX, qV] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
  · cases a using Fin.lastCases <;> cases b' using Fin.cases
    all_goals (simp only [qE, qE', qX, qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp only [mul_w_apply, rev_zero', rev_succ', block_two_apply_last_last,
      block_two_apply_castSucc_last, block_two_apply_last_castSucc, block_two_apply_castSucc_castSucc, Fin.last_zero]; try simp)
  · cases a' using Fin.lastCases <;> simp only [qV, qE, qX] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
  · simp only [qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
  · cases b' using Fin.cases <;> simp only [qV, qE', qS] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
  · cases b using Fin.cases <;> cases a' using Fin.lastCases
    all_goals (simp only [qE, qE', qX, qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp only [W_apply, rev_zero', rev_succ', block_two_apply_last_last,
      block_two_apply_castSucc_last, block_two_apply_last_castSucc, block_two_apply_castSucc_castSucc, Fin.last_zero]; try simp [Z1])
  · cases b using Fin.cases <;> simp only [qE', qS, qV] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
  · cases b using Fin.cases <;> cases b' using Fin.cases <;> simp only [qE', qS] <;> (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]) <;> simp
end Formalism.FourierDecayAlt.P.PBH
