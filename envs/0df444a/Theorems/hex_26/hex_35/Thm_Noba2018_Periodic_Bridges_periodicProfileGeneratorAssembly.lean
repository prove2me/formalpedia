-- Prove2me | Theorems.hex_26.hex_35.Thm_Noba2018_Periodic_Bridges_periodicProfileGeneratorAssembly
-- name    : Noba2018.Periodic.Bridges.periodicProfileGeneratorAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:53.682936+00:00
-- url     : https://prove2.me/theorems/2635477c-541f-5754-862f-e16760e221b8
-- title:
--   Periodic dividend profile generator from causal convolution forcing
-- statement:
--   Center the barrier convolution, identify the two causal forcing functions, and combine the exact generator terms.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_16.hex_5e.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombinationLocalJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.periodicProfileGeneratorAssembly {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r b : ℝ) (W V : ℝ → ℝ) :
    let H (x : ℝ) := convolution W V b x-W b*Wbar V (x-b)
    let D (x : ℝ) := Wdouble V (x-b)
    (∀ x > 0, L.GeneratorIntegrable W x ∧ L.GeneratorIntegrable H x ∧
      L.GeneratorIntegrable D x) →
    (∀ x > 0, DifferentiableAt ℝ W x ∧ DifferentiableAt ℝ H x ∧
      DifferentiableAt ℝ D x) →
    (L.σ = 0 ∨ ∀ x > 0, DifferentiableAt ℝ (deriv W) x ∧
      DifferentiableAt ℝ (deriv H) x ∧ DifferentiableAt ℝ (deriv D) x) →
    (∀ x > 0, discountedGenerator L q W x = 0) →
    (∀ x > 0, discountedGenerator L (q+r) H x = if x ≤ b then 0 else W x-W b) →
    (∀ x > 0, discountedGenerator L (q+r) D x = if x ≤ b then 0 else x-b) →
    (∀ x ≤ b, H x = 0 ∧ D x = 0) →
    ∀ x > 0, discountedGenerator L q (profile L q r W V b) x =
      if x ≤ b then 0 else -r*(x-b+profile L q r W V b b-profile L q r W V b x) := by sorry
