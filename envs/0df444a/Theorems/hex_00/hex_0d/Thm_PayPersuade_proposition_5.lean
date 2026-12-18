-- Prove2me | Theorems.hex_00.hex_0d.Thm_PayPersuade_proposition_5
-- name    : PayPersuade.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:56.916611+00:00
-- url     : https://prove2.me/theorems/000df439-62ef-5aa8-8a56-7bc9b5c4216f
-- title:
--   Proposition 5 — for smooth concave games, strictly sequenced iff k > −V′₊(0, μ₀)
-- statement:
--   Let (u, v) be a smooth concave game on A = [a₁, a₂] and Θ = [θ₁, θ₂] (Definition 9). In the i.i.d. model with U(μ₀) = 0, transfers are strictly sequenced at μ₀ if and only if k > −V′₊(0, μ₀).
--
--   Differences from the source:
--   - encoding: the i.i.d. base model of §2 (no exogenous public signal) → an environment with signal space Unit and M̄(θ) = μ₀ for every θ; reason: with a one-point signal space the Bayes-rule version is forced to be the identity, so this is exactly the base model
--   - encoding: V and F(0, μ₀) are the (FE) solution and its maximizers → V is the sequential value sup{V(σ) : σ obedient at μ₀, U(σ) ≥ ū}; F(0, μ₀) are the (FE) maximizers for this V; V′₊ is derivWithin on [ū, ∞); reason: by Lemma 1 (1) the (FE) solution equals the sequential value in the i.i.d. setting of §5
--   - encoding: "normalize ... U(μ₀) = 0" → hypothesis noInfoValue μ₀ = 0; reason: the standing normalization of §5.2 as a binder
--   - encoding: u, v : A × Θ → ℝ jointly C², strictly concave in a, with interior critical point and nonzero bias → real functions U, V on ℝ² that are C² on the rectangle; E.u and E.v their restrictions; the bias clause is required at every interior critical point of a ↦ E_μ u(a,θ); reason: by strict concavity the interior critical point a*(μ) is unique
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 5, p. 21

import Definitions.hex_01.hex_6b.Def_PayPersuade_Uniform

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 5 (arXiv:2503.06007v6, p. 21). Let `(u, v)` be a smooth concave game on
`A = [a₁, a₂]`, `Θ = [θ₁, θ₂]`. With i.i.d. states and `U(μ₀) = 0`, transfers are strictly
sequenced at `μ₀` if and only if `k > -V'₊(0, μ₀)`. -/
theorem proposition_5 {a₁ a₂ θ₁ θ₂ : ℝ} [Nonempty (Set.Icc a₁ a₂)] (U V : ℝ → ℝ → ℝ)
    (hgame : IsSmoothConcaveGame a₁ a₂ θ₁ θ₂ U V)
    (E : Env (Set.Icc θ₁ θ₂) (Set.Icc a₁ a₂) Unit)
    (hu : ∀ a θ, E.u a θ = U a θ) (hv : ∀ a θ, E.v a θ = V a θ)
    (μ₀ : Belief (Set.Icc θ₁ θ₂)) (hiid : E.IsIID μ₀) (hnorm : E.noInfoValue μ₀ = 0) :
    StrictlySequenced E μ₀ ↔ -frontierSlopeAtZero E μ₀ < E.k := by sorry

end PayPersuade
