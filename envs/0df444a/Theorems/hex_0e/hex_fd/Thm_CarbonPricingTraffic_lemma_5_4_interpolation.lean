-- Prove2me | Theorems.hex_0e.hex_fd.Thm_CarbonPricingTraffic_lemma_5_4_interpolation
-- name    : CarbonPricingTraffic.lemma_5_4_interpolation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:50:28.37334+00:00
-- url     : https://prove2.me/theorems/0efdea26-6e60-515c-9a38-1665642211c4
-- title:
--   Equation (14): affine interpolation of equilibria on an edge-state interval
-- statement:
--   Fix an edge state $\mathcal S=(S,\ell)$ and its polyhedron $P(\mathcal S)$ of triples $(x,\pi,\lambda)$: a path flow $x$, node potentials $\pi$ and a price $\lambda$ whose active support is consistent with $S$ and whose active affine parts are consistent with $\ell$. Let $(\underline x,\underline\pi,\underline\lambda)$ and $(\overline x,\overline\pi,\overline\lambda)$ be two points of $P(\mathcal S)$ with $\underline\lambda<\overline\lambda$. Then for every $\lambda\in[\underline\lambda,\overline\lambda]$ the flow
--
--   $$
--   x(\lambda):=\frac{\overline\lambda-\lambda}{\overline\lambda-\underline\lambda}\,\underline x+\frac{\lambda-\underline\lambda}{\overline\lambda-\underline\lambda}\,\overline x
--   $$
--
--   is a Wardrop equilibrium for the price $\lambda$, that is $x(\lambda)\in WE(\lambda)$. Moreover $x(\underline\lambda)=\underline x$ and $x(\overline\lambda)=\overline x$.
--
--   This is the affine piece (14) of the equilibrium curve used in the proof of Theorem 5.1: on each edge-state interval $[\underline\lambda,\overline\lambda]$ computed by the linear program $(\mathrm{LP}_{\mathcal S})$, the equilibria at the two endpoints are joined by a straight line of equilibria. The endpoint identities make the pieces join continuously at the breakpoints.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 30, discussion after Lemma 5.4, eq. (14)

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **Equation (14)** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, p. 30). If `(x₁, π₁, λ₁)` and `(x₂, π₂, λ₂)` lie in the edge-state
polyhedron `P(S)` with `λ₁ < λ₂`, then for every `λ ∈ [λ₁, λ₂]` the flow
`x(λ) = (λ₂ - λ)/(λ₂ - λ₁) • x₁ + (λ - λ₁)/(λ₂ - λ₁) • x₂` is a Wardrop equilibrium for price `λ`,
and `x(λ₁) = x₁`, `x(λ₂) = x₂`. -/
theorem lemma_5_4_interpolation (N : PANetwork) (hN : N.WellFormed)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1))
    (x₁ x₂ : N.PFlow) (π₁ π₂ : Fin N.nI → Fin N.nV → ℝ) (t₁ t₂ : ℝ)
    (h₁ : (x₁, π₁, t₁) ∈ N.statePoly hN S ℓ) (h₂ : (x₂, π₂, t₂) ∈ N.statePoly hN S ℓ)
    (hlt : t₁ < t₂) :
    (∀ t ∈ Set.Icc t₁ t₂,
      ((t₂ - t) / (t₂ - t₁)) • x₁ + ((t - t₁) / (t₂ - t₁)) • x₂ ∈ N.WEq hN t) ∧
    ((t₂ - t₁) / (t₂ - t₁)) • x₁ + ((t₁ - t₁) / (t₂ - t₁)) • x₂ = x₁ ∧
    ((t₂ - t₂) / (t₂ - t₁)) • x₁ + ((t₂ - t₁) / (t₂ - t₁)) • x₂ = x₂ := by sorry

end CarbonPricingTraffic
