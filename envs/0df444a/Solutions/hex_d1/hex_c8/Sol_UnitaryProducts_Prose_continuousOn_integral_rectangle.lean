-- Prove2me | solution 1 for UnitaryProducts.Prose.continuousOn_integral_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:36.25662+00:00
-- url     : https://prove2.me/submissions/dc6cf7ae-86b5-41e8-a748-c27b89afd065

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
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
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
namespace UnitaryProducts.Prose
theorem _root_.solution {F : ℝ → ℝ → A} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s ↦ ∫ u : ℝ in (0 : ℝ)..1, F s u) (Icc a b) := by
  by_cases hab : a ≤ b
  · let f : ℝ → ℝ → A := fun s u ↦ F (max a (min b s)) (max 0 (min 1 u))
    have hf : Continuous (Function.uncurry f) := by
      apply hF.comp_continuous (f := fun p : ℝ × ℝ ↦
        (max a (min b p.1), max 0 (min 1 p.2))) (by fun_prop)
      intro p
      exact ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hf 0 1
    apply hi.continuousOn.congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    simp only [f, min_eq_right hs.2, max_eq_right hs.1,
      min_eq_right hu.2, max_eq_right hu.1]
  · simp only [Icc_eq_empty hab, continuousOn_empty]
end UnitaryProducts.Prose
