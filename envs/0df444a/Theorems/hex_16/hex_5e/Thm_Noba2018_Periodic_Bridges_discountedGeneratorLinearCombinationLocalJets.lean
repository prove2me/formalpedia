-- Prove2me | Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:23:29.970487+00:00
-- url     : https://prove2.me/theorems/165eeb0a-5314-546e-968d-7a24e2874c8e
-- title:
--   Generator Linearity from Local Jets
-- statement:
--   Combine differentiable test functions with second jets at the evaluation reserve; when the Gaussian term is absent no second regularity is needed.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x a b : ℝ)
    (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hDf : DifferentiableAt ℝ f x) (hDg : DifferentiableAt ℝ g x)
    (hSecond : L.σ = 0 ∨ ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) ∧
      DifferentiableAt ℝ (deriv f) x ∧ DifferentiableAt ℝ (deriv g) x)) :
    let F (z : ℝ) := a*f z+b*g z
    L.GeneratorIntegrable F x ∧ discountedGenerator L q F x =
       a*discountedGenerator L q f x+b*discountedGenerator L q g x := by sorry
