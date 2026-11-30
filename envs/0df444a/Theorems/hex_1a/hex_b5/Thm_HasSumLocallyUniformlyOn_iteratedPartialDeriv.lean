-- Prove2me | Theorems.hex_1a.hex_b5.Thm_HasSumLocallyUniformlyOn_iteratedPartialDeriv
-- name    : HasSumLocallyUniformlyOn.iteratedPartialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:18:50.767792+00:00
-- url     : https://prove2.me/theorems/1ab58dd6-e67f-47ce-a390-4648d7f87470
-- title:
--   Has Sum Locally Uniformly On: iterated Partial Deriv
-- statement:
--   A locally uniformly convergent holomorphic series may be differentiated term by term
--   any finite number of times, with locally uniform convergence of the differentiated series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L193-L202
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L193-L202

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem HasSumLocallyUniformlyOn.iteratedPartialDeriv
    {U : Set (ι → ℂ)} {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hsum : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (is : List ι) :
    HasSumLocallyUniformlyOn (fun n => SeveralComplexVariables.iteratedPartialDeriv is (f n))
      (SeveralComplexVariables.iteratedPartialDeriv is g) U := by sorry
