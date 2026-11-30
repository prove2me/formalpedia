-- Prove2me | solution 1 for Hadamard.OrderOne.mem_divisor_support_of_simple_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:39:47.563457+00:00
-- url     : https://prove2.me/submissions/0039c284-e125-4469-8c78-6fdaeca10dd4

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (_hR : 0 < R) {u : ℂ}
    (hu_mem : u ∈ closedBall (0 : ℂ) |R|)
    (hu0 : f u = 0) (hu' : deriv f u ≠ 0) :
    u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)).support := by
  -- Compute the divisor value at `u` via the (analytic) meromorphic order.
  have hmer : MeromorphicOn f (closedBall (0 : ℂ) |R|) := fun z _ =>
    (hf.analyticAt z).meromorphicAt
  have han : AnalyticAt ℂ f u := hf.analyticAt u
  have horder : analyticOrderAt f u = 1 := by
    -- `analyticOrderAt (f· - f u) u = 1` and `f u = 0`.
    simpa [hu0] using han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hu'
  have hmerOrder : meromorphicOrderAt f u = (1 : WithTop ℤ) := by
    -- `meromorphicOrderAt = ENat.map Nat.cast (analyticOrderAt ...)`.
    simpa [horder] using han.meromorphicOrderAt_eq
  have hdiv :
      MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u = (meromorphicOrderAt f u).untop₀ :=
    MeromorphicOn.divisor_apply hmer hu_mem
  have : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u = (1 : ℤ) := by
    simp [hdiv, hmerOrder, WithTop.untop₀]
  have hdiv_ne : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u ≠ 0 := by
    simp [this]
  have : u ∈ Function.support (fun x : ℂ => MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) x) :=
    Function.mem_support.2 hdiv_ne
  simpa [Function.locallyFinsuppWithin.support] using this
end Hadamard.OrderOne
