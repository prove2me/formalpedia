-- Prove2me | Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
-- name    : CarbonPricingTraffic.lemma_4_1_strongly_monotone_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:22.940476+00:00
-- url     : https://prove2.me/theorems/029d245e-ce30-5150-94b5-f34cc5bbefdb
-- title:
--   Strongly monotone travel times: equilibria are Lipschitz in the price
-- statement:
--   Let the travel times $\tau$ be **$\mu$-strongly monotone** on the set $F$ of feasible flows, for some $\mu>0$:
--   $$\mu\,\|x-y\|^2\;\le\;\langle\tau(x)-\tau(y),x-y\rangle\qquad\text{for all }x,y\in F,$$
--   where $\|\cdot\|$ is the Euclidean norm on path flows. Let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, for a finite set $J$ of externality classes. Let $\lambda^1,\lambda^2\in\mathbb R^J$ be price vectors and let $x^1\in\mathrm{WE}(\lambda^1)$, $x^2\in\mathrm{WE}(\lambda^2)$. Write
--   $$c_{i,p}=\sum_{j\in J}(\lambda^2_j-\lambda^1_j)\,g^0_{i,p,j}$$
--   for the change of the price-induced cost on path $p$ of commodity $i$. Then:
--
--   1. The flow change is controlled by the priced externality change:
--   $$\mu\,\|x^2-x^1\|^2\;\le\;-\sum_{j\in J}(\lambda^2_j-\lambda^1_j)\bigl(G_j(x^2)-G_j(x^1)\bigr).$$
--   2. The equilibrium flow is Lipschitz in the price:
--   $$\mu^2\,\|x^2-x^1\|^2\;\le\;\|c\|^2,\qquad\text{so}\qquad \|x^2-x^1\|\le\frac{\|c\|}{\mu}.$$
--
--   Lemma 4.1 shows that, for one externality class, the total externality is nonincreasing in the price. Under strong monotonicity this becomes quantitative. In particular, $\mathrm{WE}(\lambda)$ is a single flow depending Lipschitz-continuously on $\lambda$, with constant $\|g^0\|/\mu$ in the single-class case, and the total externality $G(x(\lambda))$ is Lipschitz in $\lambda$ as well. This bounds how precisely the binary search after Remark 4.1 must locate the price to reach a given accuracy in the flow.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof, p. 25, and the binary search after Remark 4.1, p. 25; quantitative version for strongly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lipschitz stability of equilibria in the price for strongly monotone travel times**
(a quantitative form of Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, p. 25, relevant to the binary search for the price after
Remark 4.1, p. 25). Let `τ` be `μ`-strongly monotone on `F` with `μ > 0`:
`μ ‖x − y‖² ≤ ⟨τ(x) − τ(y), x − y⟩`. Let the externalities be constant, `g_{i,p,j} = g0 j (i,p)`,
and let `x₁ ∈ WE(λ¹)`, `x₂ ∈ WE(λ²)`. With `c_{i,p} = ∑_j (λ²_j − λ¹_j) g0_j(i,p)`:
(1) `μ ‖x₂ − x₁‖² ≤ −⟨c, x₂ − x₁⟩ = −∑_j (λ²_j − λ¹_j)(G_j(x₂) − G_j(x₁))`;
(2) `μ² ‖x₂ − x₁‖² ≤ ‖c‖²`, i.e. the equilibrium flow is `(‖g0‖/μ)`-Lipschitz in the price. -/
theorem lemma_4_1_strongly_monotone_lipschitz (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤
        -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
          Inst.totalExt (Inst.constExt g0) j x₁) ∧
      μ ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2 := by sorry

end CarbonPricingTraffic
