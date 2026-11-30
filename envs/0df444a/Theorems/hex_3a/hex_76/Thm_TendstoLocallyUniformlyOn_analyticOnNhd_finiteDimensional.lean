-- Prove2me | Theorems.hex_3a.hex_76.Thm_TendstoLocallyUniformlyOn_analyticOnNhd_finiteDimensional
-- name    : TendstoLocallyUniformlyOn.analyticOnNhd_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:47.941949+00:00
-- url     : https://prove2.me/theorems/3a769cb3-6f21-440d-8bd9-e358cd7ba9cf
-- title:
--   Tendsto Locally Uniformly On: analytic On Nhd finite Dimensional
-- statement:
--   The Weierstrass convergence theorem on any finite-dimensional complex normed domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L209-L222
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L209-L222

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional
public import Theorems.hex_8a.hex_c3.Thm_Differentiable_analyticOnNhd_finiteDimensional

set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem TendstoLocallyUniformlyOn.analyticOnNhd_finiteDimensional
    {U : Set E} {l : Filter κ} [l.NeBot] {f : κ → E → F} {g : E → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ g U := by sorry
