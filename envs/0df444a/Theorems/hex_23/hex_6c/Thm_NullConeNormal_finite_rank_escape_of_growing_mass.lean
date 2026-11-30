-- Prove2me | Theorems.hex_23.hex_6c.Thm_NullConeNormal_finite_rank_escape_of_growing_mass
-- name    : NullConeNormal.finite_rank_escape_of_growing_mass
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:17:09.550898+00:00
-- url     : https://prove2.me/theorems/236c9939-59c4-4982-8d42-1206471331c3
-- title:
--   Divergent marginal mass escapes every fixed finite-rank test
-- statement:
--   For a diagonal marginal in a complete Hilbert basis, fix weights in [0,1]. Exhaust the labels along a net for which the total weight tends to infinity. The normalized expectation of every bounded finite-rank operator tends to zero. No pointwise limiting complex-linear functional can have probability tending to one on the increasing finite basis projections, as a normalized normal state must.
-- source:
--   Konstantin Diachenko, Appendix D.22 normalized sewn-state audit, pull request 120. This theorem applies to the conjugate-copy marginal with squared column weights bounded by one. Its second conclusion tests normality on actual finite basis projections. https://github.com/konard/physical-unified-theory/pull/120

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field

open Filter InnerProductSpace
open scoped Topology

theorem NullConeNormal.finite_rank_escape_of_growing_mass {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {f : Filter κ} [f.NeBot]
    (cut : κ → Finset ι) (he : Tendsto cut f atTop)
    (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    (hm : Tendsto (fun a => ∑ i ∈ cut a, w i) f atTop) :
    let expectation := fun (a : κ) (T : H →L[ℂ] H) =>
      (∑ i ∈ cut a, w i)⁻¹ • (∑ i ∈ cut a, w i • inner ℂ (b i) (T (b i)))
    (∀ T : H →L[ℂ] H, FiniteDimensional ℂ (LinearMap.range T.toLinearMap) →
      Tendsto (fun a => expectation a T) f (𝓝 0)) ∧
    ¬ ∃ φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      (∀ T, Tendsto (fun a => expectation a T) f (𝓝 (φ T))) ∧
      Tendsto (fun S : Finset ι => φ (∑ i ∈ S, rankOne ℂ (b i) (b i))) atTop (𝓝 1) := by sorry
