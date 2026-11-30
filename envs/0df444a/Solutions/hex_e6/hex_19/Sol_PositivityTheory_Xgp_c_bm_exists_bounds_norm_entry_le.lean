-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_bounds.norm_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:29.111773+00:00
-- url     : https://prove2.me/submissions/c331993c-dbc7-4276-a614-1fdee37b40e6

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
namespace PositivityTheory.Xgp.c_bm_exists_bounds
theorem _root_.solution {b : ℝ} {X : Matrix m m ℂ} (hX : X.PosSemidef)
    (h : ((b : ℂ) • (1 : Matrix m m ℂ) - X).PosSemidef) (i j : m) : ‖X i j‖ ≤ b := by
  have dX : ∀ k, 0 ≤ (X k k).re ∧ (X k k).im = 0 := by
    intro k
    have := hX.diag_nonneg (i := k)
    rw [Complex.nonneg_iff] at this
    exact ⟨this.1, this.2.symm⟩
  have dN : ∀ k, (X k k).re ≤ b := by
    intro k
    have := h.diag_nonneg (i := k)
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simpa using (Complex.le_def.mp this).1
  by_cases hij : i = j
  · subst hij
    have e : X i i = ((X i i).re : ℂ) := Complex.ext (by simp) (by simp [(dX i).2])
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dX i).1]
    exact dN i
  · obtain ⟨s, hs⟩ : ∃ s, s = X i j := ⟨_, rfl⟩
    rw [← hs]
    by_cases h0 : s = 0
    · rw [h0, norm_zero]
      exact (dX i).1.trans (dN i)
    have hr : 0 < ‖s‖ := norm_pos_iff.mpr h0
    have hrc : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hss : s * star s = ((‖s‖ : ℂ)) ^ 2 := by
      show s * (starRingEnd ℂ) s = _
      rw [Complex.mul_conj']
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = star s / (‖s‖ : ℂ) := ⟨_, rfl⟩
    have hsw : s * w = (‖s‖ : ℂ) := by
      rw [hw, mul_div_assoc', hss]
      field_simp
    have hji : X j i = star s := by
      rw [hs]
      exact (hX.1.apply j i).symm
    have hws : star w = s / (‖s‖ : ℂ) := by
      rw [hw, star_div₀, star_star]
      congr 1
      simp [Complex.star_def]
    have hww : star w * w = 1 := by
      rw [hws, hw, div_mul_div_comm, hss]
      field_simp
    have e2 : star w * star s = (‖s‖ : ℂ) := by
      rw [← star_mul, hsw]
      simp [Complex.star_def]
    have key : ∀ (N : Matrix m m ℂ), star (Pi.single i 1 + Pi.single j w : m → ℂ) ⬝ᵥ (N *ᵥ (Pi.single i 1 + Pi.single j w)) =
        N i i + N i j * w + star w * N j i + star w * N j j * w := by
      intro N
      simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single, Pi.star_single, single_dotProduct, hij, Ne.symm hij, Pi.single_apply]
      ring
    have Q := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j w)
    rw [key] at Q
    have n1 : ((b : ℂ) • (1 : Matrix m m ℂ) - X) i i = b - X i i := by simp [Matrix.sub_apply]
    have n2 : ((b : ℂ) • (1 : Matrix m m ℂ) - X) j j = b - X j j := by simp [Matrix.sub_apply]
    have n3 : ((b : ℂ) • (1 : Matrix m m ℂ) - X) i j = - s := by simp [Matrix.sub_apply, Matrix.one_apply, hij, hs]
    have n4 : ((b : ℂ) • (1 : Matrix m m ℂ) - X) j i = - star s := by
      simp [Matrix.sub_apply, Matrix.one_apply, Ne.symm hij, hji]
    rw [n1, n2, n3, n4] at Q
    have eQ : (b : ℂ) - X i i + -s * w + star w * -star s + star w * ((b : ℂ) - X j j) * w =
        2 * (b : ℂ) - X i i - X j j - 2 * (‖s‖ : ℂ) := by
      linear_combination ((b : ℂ) - X j j) * hww - hsw - e2
    rw [eQ, Complex.nonneg_iff] at Q
    have := Q.1
    simp at this
    linarith [(dX i).1, (dX j).1]
end PositivityTheory.Xgp.c_bm_exists_bounds
