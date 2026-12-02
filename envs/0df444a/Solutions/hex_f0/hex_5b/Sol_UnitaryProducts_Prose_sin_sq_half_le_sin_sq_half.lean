-- Prove2me | solution 1 for UnitaryProducts.Prose.sin_sq_half_le_sin_sq_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:42.223165+00:00
-- url     : https://prove2.me/submissions/f9deec01-5f7c-4454-b412-09c16cda240c

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {φ ψ : ℝ} (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ π) :
    Real.sin (φ / 2) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hφ hψ hφψ
  have hcφ := Real.cos_two_mul (φ / 2)
  have hcψ := Real.cos_two_mul (ψ / 2)
  have hsφ := Real.sin_sq_add_cos_sq (φ / 2)
  have hsψ := Real.sin_sq_add_cos_sq (ψ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at hcφ
  rw [show 2 * (ψ / 2) = ψ by ring] at hcψ
  linarith
end UnitaryProducts.Prose
