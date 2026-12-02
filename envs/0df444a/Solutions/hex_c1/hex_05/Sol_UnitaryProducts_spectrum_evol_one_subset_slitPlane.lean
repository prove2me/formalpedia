-- Prove2me | solution 1 for UnitaryProducts.spectrum_evol_one_subset_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:36.695933+00:00
-- url     : https://prove2.me/submissions/11e52027-76a2-44c9-853c-4789d4812087

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_86.hex_55.Thm_UnitaryProducts_spectrum_evol_one_eq_exp_real
public import Theorems.hex_65.hex_66.Thm_UnitaryProducts_exp_mul_I_mem_argDomain
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian)
    (hHn : ‖H‖ < π) : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := spectrum_evol_one_eq_exp_real hH hz
  have hangle : |(-u) - 0| < π := by simpa using hu.trans_lt hHn
  have he : -I * (u : ℂ) = ((-u : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  simpa only [argDomain, neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Set.mem_setOf_eq] using exp_mul_I_mem_argDomain hangle
end UnitaryProducts
