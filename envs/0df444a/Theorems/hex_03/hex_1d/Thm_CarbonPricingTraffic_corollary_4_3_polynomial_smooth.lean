-- Prove2me | Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_smooth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:10:17.824643+00:00
-- url     : https://prove2.me/theorems/031df4de-58b8-5e1c-8dc0-1325984b9216
-- title:
--   Polynomial edge externalities are $(1,\beta(d))$-smooth
-- statement:
--   Let $\delta_{e,(i,p)}\ge0$ be edge–path incidence weights with edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$. Let $K\subseteq[0,d]$ be a finite set of degrees with $d\ge0$, and let $a_{\kappa,e}\ge0$. Consider the separable polynomial externality
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa}.
--   $$
--   Then $g$ is $(1,\beta(d))$-smooth in the sense of Definition 3.1, where $\beta(0)=0$ and $\beta(d)=d/(d+1)^{(d+1)/d}$. That is, $g\ge0$ on feasible flows, and for all feasible $x,y$,
--   $$
--   \langle g(x),y\rangle\ \le\ \langle g(y),y\rangle+\beta(d)\,\langle g(x),x\rangle .
--   $$
--
--   This is the smoothness property established in the proof of Corollary 4.3, statement 1, specialized to externalities that are polynomial in the edge load. Combined with Theorem 3.4 and Corollary 3.2, it yields the implementability factor $1/(1-\beta(d))$, the classical price-of-anarchy bound for polynomial latencies. The key step is the scalar inequality $u^\kappa v\le v^{\kappa+1}+\beta(\kappa)\,u^{\kappa+1}$ for $u,v\ge0$, an instance of Young's inequality.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Definition 3.1 (p. 14) and proof of Corollary 4.3 statement 1 (p. 23), specialized to separable externalities polynomial in the edge load

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities are `(1, β(d))`-smooth** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: Definition 3.1, p. 14, and the proof of
Corollary 4.3, statement 1, p. 23, for separable externalities polynomial in the edge load). Let
`δ_{e,(i,p)} ≥ 0` be edge–path incidence weights with edge loads `ℓ_e(x) = ∑ δ_{e,(i,p)} x_{i,p}`, let
`K ⊆ [0, d]` be a finite set of degrees and `a_{κ,e} ≥ 0`, and let
`g_{i,p}(x) = ∑_{κ ∈ K} ∑_e δ_{e,(i,p)} a_{κ,e} ℓ_e(x)^κ`. Then `g` is `(1, β(d))`-smooth on the feasible
flows, with `β(0) = 0` and `β(d) = d/(d+1)^{(d+1)/d}`:
`⟨g(x), y⟩ ≤ ⟨g(y), y⟩ + β(d) ⟨g(x), x⟩` for all feasible `x, y`. The key step is the scalar inequality
`u^κ v ≤ v^{κ+1} + β(κ) u^{κ+1}` for `u, v ≥ 0`, an instance of Young's inequality. -/
theorem corollary_4_3_polynomial_smooth (N : Inst) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    IsSmooth N (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) 1 (betaFn d) := by sorry

end CarbonPricingTraffic
