-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefSectionGrowth_proof_ab47a58c26f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:47:37.280668+00:00
-- url     : https://prove2.me/submissions/84d71ef1-50fa-4b88-8bce-0c5423c3118f

import Mathlib
import Definitions.hex_d4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
import Definitions.hex_f5.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefShiftPolynomial
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_83.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionGrowth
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace NefSectionGrowth
theorem _root_.solution (hP : NefShiftPolynomial.Statement) (hS : ShiftSectionBound.Statement) :
    NefSectionGrowth.Statement := by
  intro K _ ι _ Ω _ _ y D a hD hV hB hN
  obtain ⟨m, r, hdeg, hcoef, hr⟩ := hP K ι Ω y D a hD hV hB hN
  obtain ⟨C, hC⟩ := hS K ι Ω y D a m hD hV hB
  set G : ℝ := (genDeg (mCoordIdeal y) D a : ℝ) / (D.factorial : ℝ) with hGdef
  have hlow : (r - Polynomial.C G * Polynomial.X ^ D).degree ≤
      (Polynomial.X ^ (D - 1) : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    refine Polynomial.degree_le_of_natDegree_le ((Polynomial.natDegree_le_iff_coeff_eq_zero).mpr ?_)
    intro N hN'
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    rcases eq_or_lt_of_le (show D ≤ N by omega) with h | h
    · subst h; simp [hcoef]
    · rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  obtain ⟨C', hC'⟩ := (Polynomial.isBigO_atTop_of_degree_le _ _ hlow).bound
  refine ⟨|C| + C', ?_⟩
  filter_upwards [hr, hC, tendsto_natCast_atTop_atTop.eventually hC'] with n h1 h2 h3
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Real.norm_eq_abs] at h3
  have hq : 0 ≤ (n : ℝ) ^ (D - 1) := pow_nonneg (Nat.cast_nonneg n) _
  rw [abs_of_nonneg hq] at h3
  have hG : (genDeg (mCoordIdeal y) D a : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) = G * (n : ℝ) ^ D := by
    rw [hGdef]; ring
  rw [hG, abs_le]
  obtain ⟨h2a, h2b⟩ := h2
  rw [h1] at h2a h2b
  have h3' := abs_le.mp h3
  have hCq : C * (n : ℝ) ^ (D - 1) ≤ |C| * (n : ℝ) ^ (D - 1) := mul_le_mul_of_nonneg_right (le_abs_self C) hq
  constructor <;> nlinarith [h3'.1, h3'.2]
end NefSectionGrowth
end GroundTheory.Heights₂.Heights.HilbertSamuel
