-- Prove2me | Theorems.hex_40.hex_89.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombination
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:35:56.037485+00:00
-- url     : https://prove2.me/theorems/40892ba5-3255-57d1-8075-2c0c4aa9d0d9
-- title:
--   Linearity of the actual discounted generator
-- statement:
--   Combine derivative and integrable jump terms, using only first derivatives when the Gaussian term is zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x a b : ℝ)
    (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hDf : DifferentiableAt ℝ f x) (hDg : DifferentiableAt ℝ g x)
    (hSecond : L.σ = 0 ∨ (ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 2 g x)) :
    let F (z : ℝ) := a*f z+b*g z
    L.GeneratorIntegrable F x ∧ discountedGenerator L q F x =
       a*discountedGenerator L q f x+b*discountedGenerator L q g x := by sorry
