-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:02.155035+00:00
-- url     : https://prove2.me/submissions/7aade3fc-9f2d-4ffe-a3b3-4187e0026030

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_c1.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
import Definitions.hex_04.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftNefBig
import Definitions.hex_5c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftVolumeBound
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
theorem _root_.solution {D : ℕ} (p r : Polynomial ℝ) {C : ℝ} (hC : 0 ≤ C) (hp : p.natDegree ≤ D + 1)
    (hr : r.natDegree ≤ D) (hrD : r.coeff D ≤ 0)
    (h : ∀ q : ℕ, 1 ≤ q → p.eval (q : ℝ) ≤ C * ((q : ℝ) + 1) * r.eval (q : ℝ)) : p.coeff (D + 1) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set g : Polynomial ℝ := p - Polynomial.C C * ((Polynomial.X + 1) * r) with hg
  have hr1 : r.coeff (D + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hgc : g.coeff (D + 1) = p.coeff (D + 1) - C * r.coeff D := by
    rw [hg, Polynomial.coeff_sub, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, hr1, add_zero]
  have hgpos : 0 < g.coeff (D + 1) := by
    rw [hgc]; nlinarith
  have hgdeg : g.natDegree ≤ D + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : (Polynomial.X + 1 : Polynomial ℝ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      simp
    omega
  have hgnat : g.natDegree = D + 1 :=
    le_antisymm hgdeg (Polynomial.le_natDegree_of_ne_zero hgpos.ne')
  have hlead : 0 ≤ g.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hgnat]; exact hgpos.le
  have hdeg : 0 < g.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hgpos), hgnat]
    exact_mod_cast Nat.succ_pos D
  have ht := (g.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead).comp tendsto_natCast_atTop_atTop
  obtain ⟨q, hq1, hq⟩ := ((eventually_ge_atTop 1).and (ht.eventually (eventually_gt_atTop 0))).exists
  have hev : g.eval (q : ℝ) = p.eval (q : ℝ) - C * ((q : ℝ) + 1) * r.eval (q : ℝ) := by
    simp only [hg, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    ring
  have := h q hq1
  simp only [Function.comp_apply] at hq
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
