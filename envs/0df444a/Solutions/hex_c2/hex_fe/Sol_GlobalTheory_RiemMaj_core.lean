-- Prove2me | solution 1 for GlobalTheory.RiemMaj.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:07.210636+00:00
-- url     : https://prove2.me/submissions/3d9057c9-91bd-44d3-a3a4-cb2597b9e332

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_0c.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_BotMulVecExt
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Theorems.hex_a5.hex_09.Thm_GlobalTheory_RiemMaj_re_xi
import Theorems.hex_55.hex_44.Thm_GlobalTheory_RiemMaj_norm_dmin_ortho
import Theorems.hex_bc.hex_58.Thm_GlobalTheory_RiemMaj_hermForm_diag
import Theorems.hex_be.hex_93.Thm_GlobalTheory_RiemMaj_im_diag
import Theorems.hex_5b.hex_ce.Thm_GlobalTheory_RiemMaj_maj_eq
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d0.hex_9c.Thm_GlobalTheory_MajInv_maj_rmul
import Theorems.hex_45.hex_5c.Thm_GlobalTheory_PerBor_moveMat_diag
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_PerBor_moveMat_mulVec
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_UnitDet_eq_of_im_hermForm_eq
import Theorems.hex_34.hex_d5.Thm_GlobalTheory_UnitDet_hermForm_mulVec
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_cd.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ratio_rmul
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
import Theorems.hex_e6.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_maj_eq
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix ComplexConjugate
open GlobalTheory GlobalTheory.RiemMaj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.RiemMaj
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) {g : ℕ} (idx : Fin g ≃ X.Ψ × Fin r) {L : Type}
    (φ : L → Fin r → E) (P : L → Fin g → ℂ) (hP : ∀ a j, P a j = pc X x (φ a) (idx j))
    (hspan : Submodule.span ℝ (Set.range P) = ⊤) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re)
    (him : ∀ a b, (hermForm Hm (P a) (P b)).im = ((Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a) (φ b)) : ℚ) : ℝ)) :
    (∀ a, (hermForm Hm (P a) (P a)).re = ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 (φ a))) ∧
    (0 < r → X.κ0 = 2 * X.ξ0) ∧
    ∀ j, X.c (idx j).1 * (if ((idx j).2 : ℕ) < X.p0 then
      ‖dmin X.Gm x (idx j).1 (idx j).2.succ / dmin X.Gm x (idx j).1 (idx j).2.castSucc‖⁻¹
      else ‖dmin X.Gm x (idx j).1 (idx j).2.succ / dmin X.Gm x (idx j).1 (idx j).2.castSucc‖) ≤ (Hm j j).re := by
  classical
  have hb := FrameDegreeData.bOf_mem X hx
  have ho := FrameDegreeData.ortho_bOf X hx
  set b := FrameDegreeData.bOf X x
  have hy : rmul x b ∈ X.dom := OrthogonalFrameDomain.rmul_mem_dom X hx hb
  set N := PerBor.moveMat X.p0 idx b with hN
  have hmove : ∀ a, (fun j => pc X (rmul x b) (φ a) (idx j)) = N *ᵥ P a := fun a =>
    PerBor.moveMat_mulVec X.p0 idx hb X.Gm x (φ a) _ _ (hP a) (fun _ => rfl)
  let s : X.Ψ → ℝ := fun τ => -2 * (τ.1 X.ξ0).im
  have key : Hm = Nᵀ * ((Matrix.diagonal fun j => ((s (idx j).1 : ℝ) : ℂ)) * N.map (starRingEnd ℂ)) := by
    refine UnitDet.eq_of_im_hermForm_eq _ hspan _ _ ?_
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    rw [him, ← UnitDet.hermForm_mulVec, ← hmove, ← hmove]
    exact (im_diag X idx ho _ _).symm
  have hdiag : ∀ j, (Hm j j).re = ∑ k, s (idx k).1 * ‖N k j‖ ^ 2 := by
    intro j
    rw [key, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.map_apply, mul_left_comm, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hκ : 0 < r → X.κ0 = 2 * X.ξ0 := by
    intro hr
    refine X.κ0_xi.resolve_right fun h => ?_
    have hs : ∀ τ, s τ < 0 := fun τ => by
      have := X.κ0_sign τ
      rw [h, map_neg, map_mul, map_ofNat] at this
      simp at this
      simp only [s]
      linarith
    obtain ⟨τ0⟩ : Nonempty (E →+* ℂ) := inferInstance
    obtain ⟨τ⟩ : Nonempty X.Ψ := by
      by_cases h0 : τ0 ∈ X.Ψ
      · exact ⟨⟨_, h0⟩⟩
      · by_contra hn
        exact h0 ((X.cmType τ0).2 fun h' => hn ⟨⟨_, h'⟩⟩)
    let j := idx.symm (τ, ⟨0, hr⟩)
    have h1 := hpos (Pi.single j 1) (by simp)
    have h2 : hermForm Hm (Pi.single j 1) (Pi.single j 1) = Hm j j := by simp [hermForm]
    rw [h2, hdiag] at h1
    exact absurd h1 (not_lt.2 (Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonpos_of_nonneg (hs _).le (sq_nonneg _)))
  have hsc : 0 < r → ∀ τ, s τ = X.c τ := by
    intro hr τ
    have := X.κ0_sign τ
    rw [hκ hr, map_mul, map_ofNat] at this
    simp at this
    simp only [s, Data.c]
    rw [← Complex.abs_im_eq_norm.mpr (re_xi X τ.1), abs_of_neg (by linarith)]
    ring
  refine ⟨fun a => ?_, hκ, fun j => ?_⟩
  · rw [key, ← UnitDet.hermForm_mulVec, ← hmove, hermForm_diag X idx s, Complex.re_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Complex.re_ofReal_mul, maj_eq X (fun τ => (hy τ).1) ho, MajInv.maj_rmul X hx hb]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have : X.maj x τ (Data.emb τ.1 (φ a)) = 0 := by
        rw [← MajInv.maj_rmul X hx hb, ← maj_eq X (fun τ => (hy τ).1) ho]
        simp
      rw [this, mul_zero, mul_zero]
    · rw [hsc hr]
  · have hr : 0 < r := (idx j).2.pos
    have hc : ∀ τ, 0 ≤ X.c τ := fun τ => by unfold Data.c; positivity
    rw [hdiag]
    simp only [hsc hr]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => X.c (idx k).1 * ‖N k j‖ ^ 2)
      (fun k _ => mul_nonneg (hc _) (sq_nonneg _)) (Finset.mem_univ j))
    congr 1
    have h1 := FrameDegreeData.ratio_rmul X x hx hb (idx j).1 (idx j).2
    rw [norm_div, norm_dmin_ortho X ho, norm_dmin_ortho X ho, div_one] at h1
    rw [hN, PerBor.moveMat_diag _ _ hb]
    split_ifs
    · exact (eq_inv_of_mul_eq_one_left h1.symm).symm
    · rw [norm_inv, inv_pow]
      exact eq_inv_of_mul_eq_one_right h1.symm
end GlobalTheory.RiemMaj
