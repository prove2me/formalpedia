-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_scalar_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:42.052356+00:00
-- url     : https://prove2.me/submissions/95073110-a024-42e4-b950-2a44e4c0118c

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_5d.hex_b2.Thm_UnitaryProducts_PaperProof_cell_scalar_integral
public import Theorems.hex_db.hex_31.Thm_UnitaryProducts_PaperProof_cell_exp_cot
public import Theorems.hex_e4.hex_68.Thm_UnitaryProducts_PaperProof_cell_scalar_endpoint_zero
public import Theorems.hex_b0.hex_94.Thm_UnitaryProducts_PaperProof_closedCell_cot_difference
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
public import Theorems.hex_fa.hex_5f.Thm_UnitaryProducts_Separation_zero_or_sin_half_ne_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) {τ : ℝ}
    (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) =
      ((frameMult x - frameMult (x / 2) / 2 : ℝ) : ℂ) +
        Complex.exp (I * τ * x) * (frameMult x : ℂ) := by
  by_cases hx0 : x = 0
  · subst x
    exact (cell_scalar_endpoint_zero hτ).1.trans (cell_scalar_endpoint_zero hτ).2.symm
  · have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0
    have hxhalf : x / 2 ≠ 0 := div_ne_zero hx0 (by norm_num)
    have hs := (Separation.zero_or_sin_half_ne_zero (ne_two_pi_mul_of_abs_lt hx)).resolve_left hx0
    have hc := congrArg Complex.ofReal (closedCell_cot_difference hx0 hx)
    have he := cell_exp_cot hs
    rw [cell_scalar_integral hx0, frameMult, if_neg hx0, frameMult, if_neg hxhalf]
    push_cast at hc he ⊢
    rw [show (x : ℂ) / 2 / 2 = x / 4 by ring]
    rcases hτ with rfl | rfl
    · simp only [ofReal_div, ofReal_one, ofReal_ofNat]
      rw [show I * (1 / 2 : ℂ) * x = I * x / 2 by ring]
      field_simp
      linear_combination -(4 * (x : ℂ)) * hc + (4 * (x : ℂ)) * he.1
    · simp only [ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat]
      rw [show I * (-1 / 2 : ℂ) * x = -(I * x / 2) by ring]
      field_simp
      linear_combination -(4 * (x : ℂ)) * hc + (4 * (x : ℂ)) * he.2
end UnitaryProducts.PaperProof
