-- Prove2me | solution 1 for UnitaryProducts.Prose.isGreatest_inv_chord_phase_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:44.60949+00:00
-- url     : https://prove2.me/submissions/ca591582-b5a2-45dc-a5f8-65624c341507

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_65.hex_df.Thm_UnitaryProducts_Prose_isGreatest_inv_chord_phase
public import Theorems.hex_cc.hex_0c.Thm_UnitaryProducts_Prose_norm_chord_endpoint_eq_sqrt

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun φ : ℝ ↦ ‖(1 + u • (Complex.exp ((φ : ℂ) * I) - 1))⁻¹‖) ''
      Icc (-w / 2) (w / 2))
      (1 / ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖) := by
  rw [norm_chord_endpoint_eq_sqrt, one_div]
  exact isGreatest_inv_chord_phase hw0 hw hu
end UnitaryProducts.Prose
