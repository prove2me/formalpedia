-- Prove2me | Theorems.hex_42.hex_0d.Thm_analyticOnNhd_tsum_of_summable_norm_on_compacts
-- name    : analyticOnNhd_tsum_of_summable_norm_on_compacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:07.006972+00:00
-- url     : https://prove2.me/theorems/420d53e4-2e3a-488f-9999-d5fe869dc62b
-- title:
--   analytic On Nhd tsum of summable norm on compacts: analytic On Nhd tsum of summable norm on compacts
-- statement:
--   A series of analytic maps is analytic when its terms admit a summable uniform majorant on
--   every compact subset of the domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L95-L103
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L95-L103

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

theorem analyticOnNhd_tsum_of_summable_norm_on_compacts
    {U : Set (ι → ℂ)} {f : κ → (ι → ℂ) → F}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hmajorant : ∀ K ⊆ U, IsCompact K → ∃ M : κ → ℝ,
      Summable M ∧ ∀ n x, x ∈ K → ‖f n x‖ ≤ M n) :
    AnalyticOnNhd ℂ (fun x ↦ ∑' n, f n x) U := by sorry
