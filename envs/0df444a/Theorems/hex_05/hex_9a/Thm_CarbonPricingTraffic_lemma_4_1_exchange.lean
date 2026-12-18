-- Prove2me | Theorems.hex_05.hex_9a.Thm_CarbonPricingTraffic_lemma_4_1_exchange
-- name    : CarbonPricingTraffic.lemma_4_1_exchange
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:19:19.616484+00:00
-- url     : https://prove2.me/theorems/059a72d2-d73e-5343-95ad-80bb69efe4b3
-- title:
--   Lemma 4.1 (proof): the exchange argument for minimizers of $\Phi+\lambda G$
-- statement:
--   Let $F$ be a set and $\Phi,G:F\to\mathbb R$. Let $0\le\lambda_1<\lambda_2$, and let $x_1,x_2\in F$ be minimizers over $F$ of $\Phi_{\lambda_1}=\Phi+\lambda_1G$ and $\Phi_{\lambda_2}=\Phi+\lambda_2G$, respectively. Then
--   $$
--   \Phi(x_1)-\Phi(x_2)\le\lambda_1\bigl(G(x_2)-G(x_1)\bigr),\qquad
--   \Phi(x_1)-\Phi(x_2)\ge\lambda_2\bigl(G(x_2)-G(x_1)\bigr),
--   $$
--   hence $(\lambda_2-\lambda_1)\bigl(G(x_2)-G(x_1)\bigr)\le0$, and therefore
--   $$
--   G(x_1)\ge G(x_2)\qquad\text{and}\qquad\Phi(x_1)\le\Phi(x_2).
--   $$
--
--   This is the exchange argument proving Lemma 4.1. By Proposition 4.1, Wardrop equilibria for the price $\lambda$ minimize the potential $\Phi_\lambda$. So for constant externalities the total externality of equilibria is nonincreasing in the price, and the travel-time potential is nondecreasing. Applied to the weighted externality $\tilde G=\langle w,G\rangle$, the same statement gives Remark 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 4.1 and Remark 4.1, p. 25

import Mathlib

namespace CarbonPricingTraffic

/-- **The exchange argument in the proof of Lemma 4.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25). Let `Φ, G : X → ℝ`, `F ⊆ X`,
`0 ≤ λ₁ < λ₂`, and let `x₁, x₂ ∈ F` minimize `Φ + λ₁ G` and `Φ + λ₂ G` over `F`, respectively.
Then `Φ(x₁) - Φ(x₂) ≤ λ₁ (G(x₂) - G(x₁))`, `Φ(x₁) - Φ(x₂) ≥ λ₂ (G(x₂) - G(x₁))`,
`(λ₂ - λ₁)(G(x₂) - G(x₁)) ≤ 0`, hence `G(x₁) ≥ G(x₂)` and `Φ(x₁) ≤ Φ(x₂)`. -/
theorem lemma_4_1_exchange {X : Type} (F : Set X) (Φ G : X → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : X)
    (hl₁ : 0 ≤ l₁) (hl : l₁ < l₂) (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F)
    (hmin₁ : ∀ y ∈ F, Φ x₁ + l₁ * G x₁ ≤ Φ y + l₁ * G y)
    (hmin₂ : ∀ y ∈ F, Φ x₂ + l₂ * G x₂ ≤ Φ y + l₂ * G y) :
    Φ x₁ - Φ x₂ ≤ l₁ * (G x₂ - G x₁) ∧ Φ x₁ - Φ x₂ ≥ l₂ * (G x₂ - G x₁) ∧
    (l₂ - l₁) * (G x₂ - G x₁) ≤ 0 ∧ G x₂ ≤ G x₁ ∧ Φ x₁ ≤ Φ x₂ := by sorry

end CarbonPricingTraffic
