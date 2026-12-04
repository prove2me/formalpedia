-- Prove2me | solution 1 for GlobalTheory.CentreCusp.exists_freeBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:52:11.668056+00:00
-- url     : https://prove2.me/submissions/ccd272f7-0523-43b9-8884-13346fb5a055

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Definitions.hex_a8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsPhlaBound
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_64.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DivisionWithBasisOfDivision
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
import Theorems.hex_20.hex_20.Thm_GlobalTheory_CentreCusp_frame_bound3
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_CentreCusp_eq_one_of_cong
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_Up_BallExPf_exists_frame
import Theorems.hex_c9.hex_4b.Thm_GlobalTheory_Up_BallExPf_gram_iff
import Theorems.hex_8a.hex_4c.Thm_GlobalTheory_Up_BallExPf_hq_conj
import Theorems.hex_b8.hex_c1.Thm_GlobalTheory_Up_BallExPf_hq_ct_mul
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_eb.hex_5f.Thm_GlobalTheory_Up_isOrth_lact_of_isUStab
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_51.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_rmul
import Theorems.hex_74.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_orthogonalFrame_det_ne_zero
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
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
import Theorems.hex_7f.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_isLattice
import Theorems.hex_6e.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_selfDual
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_9d.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_semistable
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory.Up GlobalTheory.PoleDbar GlobalTheory.Up.OrbitInterpolation
open GlobalTheory GlobalTheory.CentreCusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.Up.BallExPf
namespace GlobalTheory.CentreCusp
theorem _root_.solution {r : ℕ} (X : DataX E r) {N : ℕ} (hN : 5 ≤ N)
    (hL : ∀ γ ∈ X.Γ, ∀ x ∈ X.L', ∃ y ∈ X.L', (γ : Matrix (Fin r) (Fin r) E) *ᵥ x - x = (N : E) • y) :
    ∃ x0, IsOrth X.toData x0 ∧ FreeBall X.toData X.Γ x0 (1 / 4) := by
  have hU := X.Γ_stab
  obtain ⟨M, -, hNC⟩ := ReciprocityTheory.MultiplicativeHeights.Closed.semistable E r (MajorantOrthogonality.pform X.toData) X.L'
    (MajorantOrthogonality.isLattice X) (MajorantOrthogonality.selfDual X)
  have hex : ∀ τ : X.Ψ, ∃ x : Matrix (Fin r) (Fin r) ℂ,
      xᴴ * (MajorantOrthogonality.pform X.toData).G.map τ.1 * x = ReciprocityTheory.MultiplicativeHeights.signMat X.p0 r ∧
        xᴴ * M.H τ.1 * x = 1 := fun τ => by
    obtain ⟨P, hP, hPg⟩ := X.signature τ
    exact exists_frame (M.posDef τ.1) (M.major τ.1) hP ((gram_iff X.toData τ.1 P).1 hPg)
  choose y hy1 hy2 using hex
  let x0 : Frame X.Ψ r := fun τ => y τ
  have hx0 : ∀ τ, mat x0 τ = y τ := fun _ => rfl
  have h0 : IsOrth X.toData x0 := fun τ => (gram_iff X.toData τ.1 _).2 (hy1 τ)
  refine ⟨x0, h0, le_rfl, hU, fun γ hγ hne x hx hlt => ?_⟩
  by_contra hlt2
  rw [not_le] at hlt2
  obtain ⟨x1, h1, b, hb, rfl⟩ := ortho_holds r X.toData x hx
  rw [FundSetPf.lact_rmul, rhX_rmul _ _ hb] at hlt2
  rw [rhX_rmul _ _ hb] at hlt
  have h2 := isOrth_lact_of_isUStab (hU γ hγ) h1
  have hk : (0 : ℝ) ≤ 3 := by norm_num
  have hΨ : ∀ (τ : X.Ψ) (w : Fin r → ℂ),
      ReciprocityTheory.MultiplicativeHeights.hq (M.H τ.1) ((γ : Matrix (Fin r) (Fin r) E).map τ.1 *ᵥ w) ≤
        3 ^ 2 * ReciprocityTheory.MultiplicativeHeights.hq (M.H τ.1) w := by
    intro τ w
    have hu : IsUnit (y τ).det := isUnit_iff_ne_zero.mpr (LUPf.orthogonalFrame_det_ne_zero X.toData x0 h0 τ)
    have hu1 : IsUnit (mat x1 τ).det := isUnit_iff_ne_zero.mpr (LUPf.orthogonalFrame_det_ne_zero X.toData x1 h1 τ)
    have hH : M.H τ.1 = ((y τ)⁻¹)ᴴ * (y τ)⁻¹ := by
      calc M.H τ.1 = (y τ * (y τ)⁻¹)ᴴ * M.H τ.1 * (y τ * (y τ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hu]; simp
        _ = ((y τ)⁻¹)ᴴ * ((y τ)ᴴ * M.H τ.1 * y τ) * (y τ)⁻¹ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hy2, Matrix.mul_one]
    rw [hH, hq_ct_mul, hq_ct_mul]
    have b1 := (frame_bound3 X.toData h0 h1 hlt.le τ ((y τ)⁻¹ *ᵥ w)).1
    have b2 := (frame_bound3 X.toData h0 h2 hlt2.le τ ((mat x1 τ)⁻¹ *ᵥ w)).2
    have e : mat (lact γ x1) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x1 τ := rfl
    rw [hx0, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu] at b1
    rw [hx0, e, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu1,
      ← Matrix.mulVec_mulVec] at b2
    calc _ ≤ _ := b2
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 hk
      _ = _ := by ring
  refine hne (Units.ext (eq_one_of_cong hN M.H M.posDef X.L' _ hNC (fun σ w => ?_) (hL γ hγ)))
  · by_cases hσ : σ ∈ X.Ψ
    · exact hΨ ⟨σ, hσ⟩ w
    · have hσ' : ComplexEmbedding.conjugate σ ∈ X.Ψ := not_not.1 fun h' => hσ ((X.cmType σ).2 h')
      have h := hΨ ⟨_, hσ'⟩ (star w)
      have e1 : M.H (ComplexEmbedding.conjugate σ) = (M.H σ).map (starRingEnd ℂ) := M.conj_compat σ
      have e2 : (γ : Matrix (Fin r) (Fin r) E).map (ComplexEmbedding.conjugate σ) *ᵥ star w =
          star ((γ : Matrix (Fin r) (Fin r) E).map σ *ᵥ w) := by
        funext k
        simp [Matrix.mulVec, dotProduct, ComplexEmbedding.conjugate_coe_eq]
      simp only at h
      rwa [e1, e2, hq_conj, hq_conj] at h
end GlobalTheory.CentreCusp
