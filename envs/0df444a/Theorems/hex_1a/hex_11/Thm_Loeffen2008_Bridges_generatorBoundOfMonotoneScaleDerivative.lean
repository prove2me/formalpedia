-- Prove2me | Theorems.hex_1a.hex_11.Thm_Loeffen2008_Bridges_generatorBoundOfMonotoneScaleDerivative
-- name    : Loeffen2008.Bridges.generatorBoundOfMonotoneScaleDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:18:37.682295+00:00
-- url     : https://prove2.me/theorems/1a116dc9-5e03-5d4c-bb3d-835342be3aff
-- title:
--   The generator inequality above the last minimum of the scale derivative
-- statement:
--   For the spectrally negative Lévy model and regular scale function in Loeffen’s Theorem 2, monotonicity of the scale derivative to the right of its greatest minimizer makes the discounted generator of that barrier value nonpositive above the barrier.
-- source:
--   Loeffen (2008), Theorem 2; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.generatorBoundOfMonotoneScaleDerivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))
    : let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
      let a := sSup S
      IsGreatest S a → MonotoneOn (scaleDeriv W) (Ici a) →
      ∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
        X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0 := by sorry
