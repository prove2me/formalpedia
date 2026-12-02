-- Prove2me | solution 1 for UnitaryProducts.Prose.norm_chord_endpoint_eq_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:31:39.324348+00:00
-- url     : https://prove2.me/submissions/45ae8e65-11f0-49fb-b591-5b9b3b3f552b

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_34.hex_8d.Thm_UnitaryProducts_norm_sq_unit_chord
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution (w u : ℝ) :
    ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ =
      Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))) := by
  have he := norm_sq_unit_chord (Complex.exp (((w / 2 : ℝ) : ℂ) * I))
    (Complex.norm_exp_ofReal_mul_I _) u
  have hre : (Complex.exp (((w / 2 : ℝ) : ℂ) * I)).re = Real.cos (w / 2) := by
    simp [Complex.exp_re]
  rw [hre] at he
  rw [← he, Real.sqrt_sq (norm_nonneg _)]
end UnitaryProducts.Prose
