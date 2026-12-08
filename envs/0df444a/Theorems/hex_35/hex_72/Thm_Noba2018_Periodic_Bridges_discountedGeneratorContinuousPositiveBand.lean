-- Prove2me | Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:37:55.815853+00:00
-- url     : https://prove2.me/theorems/357253c2-272a-5a8d-ab1c-6dd1eb341e1d
-- title:
--   Continuity of the actual discounted generator on positive reserves
-- statement:
--   Apply dominated convergence using the uniform local Lévy quadratic envelope.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ x < 0, f x = 0)
    (hC : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContinuousOn (discountedGenerator L q f) (Ioi 0) := by sorry
