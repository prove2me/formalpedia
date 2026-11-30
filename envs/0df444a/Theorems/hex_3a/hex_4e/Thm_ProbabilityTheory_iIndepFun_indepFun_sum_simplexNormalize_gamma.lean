-- Prove2me | Theorems.hex_3a.hex_4e.Thm_ProbabilityTheory_iIndepFun_indepFun_sum_simplexNormalize_gamma
-- name    : ProbabilityTheory.iIndepFun.indepFun_sum_simplexNormalize_gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:25:30.754456+00:00
-- url     : https://prove2.me/theorems/3a4e6cfa-f06e-43f8-9b6d-351349495db9
-- title:
--   i Indep Fun: indep Fun sum simplex Normalize gamma
-- statement:
--   The total of independent Gamma variables is independent of their ratios to that total.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L250-L258
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L250-L258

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
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}

theorem ProbabilityTheory.iIndepFun.indepFun_sum_simplexNormalize_gamma
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    IndepFun (fun ω => ∑ i, X i ω) (fun ω i => X i ω / ∑ j, X j ω) P := by sorry
