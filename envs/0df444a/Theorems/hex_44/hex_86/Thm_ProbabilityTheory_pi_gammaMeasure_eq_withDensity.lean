-- Prove2me | Theorems.hex_44.hex_86.Thm_ProbabilityTheory_pi_gammaMeasure_eq_withDensity
-- name    : ProbabilityTheory.pi_gammaMeasure_eq_withDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:38:06.481593+00:00
-- url     : https://prove2.me/theorems/4486ded8-8758-5094-a226-fefdf336bc99
-- title:
--   Probability Theory: pi gamma Measure eq with Density
-- statement:
--   The finite product of Gamma measures has the product of their densities.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L67-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L67-L83

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.pi_gammaMeasure_eq_withDensity {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun i => gammaMeasure (b i) r) =
      volume.withDensity (fun x : ι → ℝ => ∏ i, gammaPDF (b i) r (x i)) := by sorry
