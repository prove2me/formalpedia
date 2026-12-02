-- Prove2me | solution 1 for UnitaryProducts.Prose.tendsto_scaled_cot_half_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:04.529335+00:00
-- url     : https://prove2.me/submissions/a93aba30-528d-460d-9e97-4c02f04cab2c

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_a6.hex_80.Thm_UnitaryProducts_Prose_cot_half_width_reflect
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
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
theorem _root_.solution :
    Tendsto (fun θ : ℝ ↦ θ * Real.cot ((2 * π - θ) / 2)) (𝓝[>] 0) (𝓝 (-2)) := by
  have hc : ContinuousAt (fun θ : ℝ ↦
      -2 * Real.cos (θ / 2) / Real.sinc (θ / 2)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · exact Real.continuous_sinc.continuousAt.comp (by fun_prop)
    · simp
  have hl : Tendsto (fun θ : ℝ ↦ -2 * Real.cos (θ / 2) / Real.sinc (θ / 2))
      (𝓝[>] 0) (𝓝 (-2)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hn : θ ≠ 0 := ne_of_gt hθ
  rw [cot_half_width_reflect, Real.cot_eq_cos_div_sin,
    Real.sinc_of_ne_zero (div_ne_zero hn two_ne_zero)]
  field_simp
end UnitaryProducts.Prose
