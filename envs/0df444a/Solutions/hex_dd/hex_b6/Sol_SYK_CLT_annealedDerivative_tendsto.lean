-- Prove2me | solution 1 for SYK.CLT.annealedDerivative_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:12.299147+00:00
-- url     : https://prove2.me/submissions/fe66950c-2e6a-46d6-ab07-c856653ef270

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
namespace SYK.CLT
theorem _root_.solution {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n ↦ deriv (fun b ↦ Real.log (S.meanZ b n)) β / (S.N n : ℝ))
      atTop (𝓝 (deriv hFE.ℓ β)) :=
  hFE.derivative_limit.tendsto_at (Set.mem_univ β)
end SYK.CLT
