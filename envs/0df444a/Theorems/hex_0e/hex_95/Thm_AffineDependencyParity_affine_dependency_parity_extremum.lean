-- Prove2me | Theorems.hex_0e.hex_95.Thm_AffineDependencyParity_affine_dependency_parity_extremum
-- name    : AffineDependencyParity.affine_dependency_parity_extremum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:32:42.24653+00:00
-- url     : https://prove2.me/theorems/0e95c027-3e95-5897-a5e9-1c7346dff549
-- title:
--   Parity-bias extremum from a unique affine dependency
-- statement:
--   Let x₁,…,x_M be distinct points of F₂^ℓ that affinely span F₂^ℓ, with M=ℓ+2, and suppose there is exactly one nonzero affine dependence among them, supported on D with |D|=r. For any probability weights p on these points, define the parity bias at a nonzero linear functional a as |Σᵢ pᵢ(-1)^(a·xᵢ)|, and let β(p) be the maximum over all nonzero a. Then the minimum of β over all probability weights is 1−2/(q+r/2), where q=M−r; it is attained with weight 1/[2(q+r/2)] at each point in D and 1/(q+r/2) at each point outside D. The formalization uses the complete finite F₂^ℓ point domain, explicitly excludes the zero test from the maximum, and retains the distinctness, affine spanning, unique-dependence, and probability-weight assumptions. This is a finite distribution extremum and makes no cryptographic claim.
-- source:
--   P05:055, historical research record P05.jsonl line 54

import Definitions.hex_03.hex_02.Def_T69P05AffineParity

theorem AffineDependencyParity.affine_dependency_parity_extremum (ell r M : ℕ) (x : Fin M → AffineDependencyParity.Point ell) (D : Finset (Fin M)) (hM : M = ell + 2) (hDistinct : Function.Injective x) (hSpan : AffineDependencyParity.AffinelySpans x) (hDependency : AffineDependencyParity.IsAffineDependency x (AffineDependencyParity.DependencyVector D)) (hDependencyNonzero : AffineDependencyParity.IsNonzero (AffineDependencyParity.DependencyVector D)) (hUnique : ∀ c : Fin M → ZMod 2, AffineDependencyParity.IsAffineDependency x c → c = 0 ∨ c = AffineDependencyParity.DependencyVector D) (hD : D.card = r) : (∀ p : AffineDependencyParity.Weights M, AffineDependencyParity.ProbabilityWeights p → 1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2) ≤ AffineDependencyParity.MaxParityBias x p) ∧ (∃ p₀ : AffineDependencyParity.Weights M, AffineDependencyParity.ProbabilityWeights p₀ ∧ (∀ i, p₀ i = if i ∈ D then 1 / (2 * ((M - r : ℝ) + (r : ℝ) / 2)) else 1 / ((M - r : ℝ) + (r : ℝ) / 2)) ∧ AffineDependencyParity.MaxParityBias x p₀ = 1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2)) := by sorry
