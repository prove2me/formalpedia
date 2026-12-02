-- Prove2me | solution 1 for UnitaryProducts.Paper.paper_series_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:01.354286+00:00
-- url     : https://prove2.me/submissions/378f92ca-8887-4d0b-90e9-eb7697e49e73

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_b2.hex_22.Thm_UnitaryProducts_Corrector_hasDerivAt_frameMult
public import Theorems.hex_a1.hex_f7.Thm_UnitaryProducts_Paper_deriv_frameMult_eq_partialFractions
public import Theorems.hex_1f.hex_d3.Thm_UnitaryProducts_Paper_frameMult_eq_partialFractions
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 * π) :
    (∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2)) = frameBound x ∧
      deriv (fun y : ℝ ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-y^2)) x = frameLip x := by
  have ha : |x| < 2*π := by rwa [abs_of_nonneg hx0]
  exact ⟨(frameMult_eq_partialFractions (ne_two_pi_mul_of_abs_lt ha)).symm.trans
      (by simpa only [abs_of_nonneg hx0] using (frameBound_abs_eq_frameMult ha).symm),
    (deriv_frameMult_eq_partialFractions ha).symm.trans (hasDerivAt_frameMult ha).deriv⟩
end UnitaryProducts.Paper
