-- Prove2me | Theorems.hex_0c.hex_b4.Thm_ProbabilityTheory_gammaPDF_radial
-- name    : ProbabilityTheory.gammaPDF_radial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:41:07.588359+00:00
-- url     : https://prove2.me/theorems/0cb4f5e4-5d99-572c-8668-ea0331e8bffb
-- title:
--   Probability Theory: gamma PDF radial
-- statement:
--   Nonnegative density factorization in radial coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L152-L160
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L152-L160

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

theorem ProbabilityTheory.gammaPDF_radial [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {u : ι → ℝ} (hu : u ∈ stdSimplexInterior) :
    ENNReal.ofReal (t ^ (Fintype.card ι - 1)) * (∏ i, gammaPDF (b i) r (t * u i)) =
      gammaPDF (∑ i, b i) r t * dirichletPdf b u := by sorry
