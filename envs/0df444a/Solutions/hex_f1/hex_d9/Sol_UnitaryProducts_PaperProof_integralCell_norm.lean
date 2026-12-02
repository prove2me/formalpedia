-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCell_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:36.515406+00:00
-- url     : https://prove2.me/submissions/4c99bb11-eb10-4cd4-828c-80bfd9dce598

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_5d.hex_b1.Thm_UnitaryProducts_PaperProof_integralCell_norm_eq_integral
public import Theorems.hex_7a.hex_7d.Thm_UnitaryProducts_Paper_UnitStepsProse_abs_integral_abs_zero
public import Theorems.hex_45.hex_e2.Thm_UnitaryProducts_norm_evol_conj_le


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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) :
    ‖integralCell Ω D τ‖ ≤ ‖integralCell Ω D 0‖ + τ ^ 2 * ‖D‖ / 2 := by
  have hint : ‖∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)‖ ≤ τ ^ 2 / 2 * ‖D‖ := by
    have hn (s : ℝ) : ‖s • (evol Ω (-s) * D * evol Ω s)‖ ≤ |s| * ‖D‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_evol_conj_le hΩ D s) (abs_nonneg s)
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ hn)
      ((by fun_prop : Continuous fun s : ℝ ↦ |s| * ‖D‖).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, abs_mul, abs_of_nonneg (norm_nonneg D)]
    rw [abs_integral_abs_zero τ]
  rw [integralCell_norm_eq_integral hΩ D τ]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl hint)).trans_eq (by ring)
end UnitaryProducts.PaperProof
