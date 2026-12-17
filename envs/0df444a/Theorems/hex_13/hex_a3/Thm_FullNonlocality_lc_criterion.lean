-- Prove2me | Theorems.hex_13.hex_a3.Thm_FullNonlocality_lc_criterion
-- name    : FullNonlocality.lc_criterion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:28.647262+00:00
-- url     : https://prove2.me/theorems/13a36044-fb0f-5c75-987f-149553cdfdf7
-- title:
--   Local-content criterion — Eq. (5), the zero-pattern characterization of full nonlocality, and the lower bound (B2)-(B3)
-- statement:
--   Let $p(a,b|x,y)$ be a distribution of a finite Bell scenario.
--
--   (i) (Eq. (5)) Suppose $p=q\sum_{\boldsymbol\alpha,\boldsymbol\beta}w(\boldsymbol\alpha,\boldsymbol\beta)D_{\boldsymbol\alpha,\boldsymbol\beta}+(1-q)\,p_{NL}$ with $q\in[0,1]$, $w$ a probability vector on the local deterministic strategies and $p_{NL}$ a behaviour. If $q\,w(\boldsymbol\alpha,\boldsymbol\beta)>0$, then $D_{\boldsymbol\alpha,\boldsymbol\beta}(a,b|x,y)=0$ for every $(a,b,x,y)$ with $p(a,b|x,y)=0$.
--
--   (ii) If $p$ is a behaviour, then $p$ is fully nonlocal ($\mathrm{LC}(p)=0$) if and only if every local deterministic strategy hits a zero of $p$: for all $\boldsymbol\alpha,\boldsymbol\beta$ there are $x,y$ with $p(\alpha_x,\beta_y|x,y)=0$.
--
--   (iii) (Eqs. (B2)-(B3)) If $p$ is a behaviour and for some $\boldsymbol\alpha,\boldsymbol\beta$ and $0<q\le1$ we have $p(\alpha_x,\beta_y|x,y)\ge q$ for all $x,y$, then $\mathrm{LC}(p)\ge q$.
--
--   Differences from the source:
--   - reading: "p is fully nonlocal" iff "every D_{α,β} violates (5)" (the "if" on p. 2 and the converse "shown in App. B") → one equivalence (ii) for every behaviour p; reason: the paper states both directions; App. B proves the converse via (B2)-(B3)
--   - reading: (B2): p(α_x, β_y|x, y) ≥ q > 0, with the weight q of the decomposition (B3) → additionally q ≤ 1; reason: q is a weight in Eq. (2); q ≤ 1 is automatic when there is at least one input pair (q ≤ p ≤ 1) and excludes only q > 1 in a scenario without inputs, where LC = 1
--   - encoding: distribution p with inputs x ∈ [n], y ∈ [n'] and outputs in [mA], [mB]; "distribution" in (ii)-(iii) → p : Fin mA → Fin mB → Fin n → Fin n' → ℝ, 0-based, with IsBehaviour p as a hypothesis in (ii) and (iii); reason: Lean convention; the paper's distributions are probability distributions
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Local-content criterion (Sec. II A, Eq. (5); App. B, Eqs. (B2)-(B3)), p. 2

import Mathlib
import Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent

set_option autoImplicit false

open BellDetEff.TwoParty

namespace FullNonlocality

/-- Local-content criterion (arXiv:2604.26605v1, Sec. II A, Eq. (5), p. 2; App. B, Eqs. (B2)-(B3),
p. 11). For a distribution `p` of a finite Bell scenario:
(i) Eq. (5): if `p = q · ∑_{α,β} w(α, β) D_{α,β} + (1 − q) · pNL` and the strategy `D_{α,β}` has
weight `q · w(α, β) > 0`, then `D_{α,β}` vanishes wherever `p` vanishes;
(ii) a behaviour `p` is fully nonlocal (`LC(p) = 0`) iff every local deterministic strategy
`D_{α,β}` hits a zero of `p`, i.e. `p(α_x, β_y|x, y) = 0` for some `(x, y)`;
(iii) Eqs. (B2)-(B3): if `p(α_x, β_y|x, y) ≥ q > 0` for all `x, y`, then `LC(p) ≥ q`. -/
theorem lc_criterion {n n' mA mB : ℕ} (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) :
    (∀ (q : ℝ) (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
        (pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ),
        0 ≤ q → q ≤ 1 → IsStrategyWeights w → IsBehaviour pNL →
        (∀ a b x y, p a b x y = q * localMix w a b x y + (1 - q) * pNL a b x y) →
        ∀ α β, 0 < q * w α β →
          ∀ a b x y, p a b x y = 0 → deterministic α β a b x y = 0) ∧
    (IsBehaviour p →
        (localContent p = 0 ↔
          ∀ (α : Fin n → Fin mA) (β : Fin n' → Fin mB), ∃ x y, p (α x) (β y) x y = 0)) ∧
    (IsBehaviour p → ∀ (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (q : ℝ), 0 < q → q ≤ 1 →
        (∀ x y, q ≤ p (α x) (β y) x y) → q ≤ localContent p) := by sorry

end FullNonlocality
