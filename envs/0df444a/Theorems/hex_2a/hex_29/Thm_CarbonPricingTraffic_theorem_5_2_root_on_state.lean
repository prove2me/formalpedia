-- Prove2me | Theorems.hex_2a.hex_29.Thm_CarbonPricingTraffic_theorem_5_2_root_on_state
-- name    : CarbonPricingTraffic.theorem_5_2_root_on_state
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:12:44.41242+00:00
-- url     : https://prove2.me/theorems/2a29c925-e507-5ad8-838b-05141ffd2971
-- title:
--   Theorem 5.2 (proof): the minimal price is the affine root on a straddling state interval
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a single class of constant externalities, with total externality $G$ and budget $B$. Let $(S,\ell)$ be an edge state with state interval $\Lambda(S)$. Suppose $0\le\lambda_-\le\lambda_+$, $[\lambda_-,\lambda_+]\subseteq\Lambda(S)$, and $x_-\in WE(\lambda_-)$, $x_+\in WE(\lambda_+)$ satisfy
--
--   $$G(x_-)>B\ge G(x_+).$$
--
--   Then the price
--
--   $$\lambda^*=\lambda_-+\frac{G(x_-)-B}{G(x_-)-G(x_+)}\,(\lambda_+-\lambda_-)\in(\lambda_-,\lambda_+]$$
--
--   is the least $\lambda\ge0$ such that some $x\in WE(\lambda)$ satisfies $G(x)\le B$. Moreover, every $x\in WE(\lambda^*)$ satisfies $G(x)=B$.
--
--   This is the terminating case of the binary search in the proof of Theorem 5.2: once a state interval straddles the budget, the minimal price is obtained by solving one affine equation.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (pp. 32-33): 'If G(x(λ)) > B and G(x(λ̄)) ≤ B, there is a unique λ ∈ (λ, λ̄] such that G(x(λ)) = B and this value can be computed explicitly and yields the solution'

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **Theorem 5.2, the explicit root on a state interval** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, pp. 32–33).
Let `[λ₋, λ₊] ⊆ Λ(S)` be contained in the state interval of an edge state `(S, ℓ)`, with
`0 ≤ λ₋ ≤ λ₊`, and let `x₋ ∈ WE(λ₋)`, `x₊ ∈ WE(λ₊)` with `G(x₋) > B ≥ G(x₊)`. Then the price
`λ* = λ₋ + (G(x₋) − B)/(G(x₋) − G(x₊)) · (λ₊ − λ₋)` is the minimal price `λ ≥ 0` with an
equilibrium respecting `B`, and every equilibrium at `λ*` has total externality exactly `B`. -/
theorem theorem_5_2_root_on_state (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1)) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ N.stateInterval hN S ℓ) (xa xb : N.PFlow)
    (hxa : xa ∈ N.WEq hN a) (hxb : xb ∈ N.WEq hN b) (hGa : B < N.Gx xa) (hGb : N.Gx xb ≤ B) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}
        (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)) ∧
      ∀ x ∈ N.WEq hN (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)), N.Gx x = B := by sorry

end CarbonPricingTraffic
