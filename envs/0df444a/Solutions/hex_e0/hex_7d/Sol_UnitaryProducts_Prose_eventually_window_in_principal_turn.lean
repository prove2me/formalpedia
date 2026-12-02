-- Prove2me | solution 1 for UnitaryProducts.Prose.eventually_window_in_principal_turn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:29:08.590234+00:00
-- url     : https://prove2.me/submissions/4aec70d7-10fc-4ac2-9bd3-643d0e5df575

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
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
theorem _root_.solution {a : ℝ → ℝ} {s₀ θ : ℝ} {S : Set ℝ}
    (ha : ContinuousWithinAt a S s₀) (hθ : 0 < θ) :
    ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < θ / 2 ∧
      ∀ x ∈ Icc (a s) (a s + (2 * π - θ)),
        x - (a s₀ + (2 * π - θ) / 2) ∈ Ioo (-π) π := by
  have he : ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < θ / 2 := by
    have ht := (ha.sub (continuousWithinAt_const (b := a s₀))).abs
    have hl := ht.eventually (gt_mem_nhds (show |a s₀ - a s₀| < θ / 2 by
      simpa using half_pos hθ))
    exact hl
  filter_upwards [he] with s hs
  refine ⟨hs, fun x hx ↦ ?_⟩
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  constructor <;> linarith [hx.1, hx.2]
end UnitaryProducts.Prose
