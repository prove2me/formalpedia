-- Prove2me | Theorems.hex_2e.hex_af.Thm_CarbonPricingTraffic_lemma_4_1_polynomial_approximate_monotone
-- name    : CarbonPricingTraffic.lemma_4_1_polynomial_approximate_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:53:48.133584+00:00
-- url     : https://prove2.me/theorems/2eaf5514-6bdb-5168-a804-043589723245
-- title:
--   Polynomial externalities of degree $\le d$: a price increase raises $G$ by at most a factor $d+1$
-- statement:
--   Consider a traffic network with a single externality class whose travel times $\tau$ have a convex potential $\Phi$. Let $\delta_{e,(i,p)}\ge0$ be edge–path incidence weights with edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$. Let the externality be separable and polynomial in the edge loads, with a finite set of degrees $K\subseteq[0,d]$, $d\ge0$, and coefficients $a_{\kappa,e}\ge0$:
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa}.
--   $$
--   Then for prices $0\le\lambda_1<\lambda_2$ and Wardrop equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$,
--   $$
--   G(x_2)\ \le\ (d+1)\,G(x_1).
--   $$
--
--   Lemma 4.1 shows that for constant externalities ($d=0$) the total externality is nonincreasing in the price. Example 4.3 shows that this fails already for affine externalities ($d=1$). This statement shows how badly it can fail for polynomial externalities: raising the price can increase the total externality by at most the factor $d+1$. For $d=0$ this recovers the monotonicity of Lemma 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 (p. 25), Corollary 4.3 and its proof (pp. 23-24), Example 4.3 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: the total externality grows by at most a factor `d + 1` when the
price rises** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: Lemma 4.1, p. 25, Corollary 4.3, pp. 23–24, Example 4.3, p. 26). Let `τ` have a
convex potential `Φ`, let `δ_{e,(i,p)} ≥ 0` be edge–path incidence weights with edge loads
`ℓ_e(x) = ∑_{(i,p)} δ_{e,(i,p)} x_{i,p}`, and let the single externality class be separable polynomial
in the edge loads with degrees `K ⊆ [0, d]` and coefficients `a_{κ,e} ≥ 0`:
`g_{i,p}(x) = ∑_{κ ∈ K} ∑_e δ_{e,(i,p)} a_{κ,e} ℓ_e(x)^κ`. Then for prices `0 ≤ λ₁ < λ₂` and equilibria
`x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`: `G(x₂) ≤ (d + 1) G(x₁)`. -/
theorem lemma_4_1_polynomial_approximate_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t₂)) :
    Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x₂ ≤
      (d + 1) * Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x₁ := by sorry

end CarbonPricingTraffic
