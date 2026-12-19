-- Prove2me | Theorems.hex_44.hex_f3.Thm_ReputationExit_assumption_3_comb_noise
-- name    : ReputationExit.assumption_3_comb_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:25:39.051499+00:00
-- url     : https://prove2.me/theorems/44f39d50-e184-5e51-8b4e-d951389cea9a
-- title:
--   Assumption 3 for comb-modulated hyperbolic secant noise
-- statement:
--   An explicit noise density for which Assumption 3 of Luo, *Reputation in the Shadow of Exit* (p. 20) holds, although the density carries a comb of arbitrarily high frequency and is far from log-concave.
--
--   **Comb packet.** For a frequency $M\in\mathbb R$ let
--   $$P_M(x)=\big(\max\{1-16(x-\tfrac12)^2,\,0\}\big)^2\,\big(\max\{\cos(2\pi Mx),\,0\}\big)^2 .$$
--   The first factor is a $C^1$ bump supported on $(\tfrac14,\tfrac34)$. The second factor is a $C^1$ comb of period $1/M$, and it satisfies $B(y)\,B(y+\tfrac12)=0$ when $B(y)=\max\{\cos 2\pi y,0\}^2$. Thus $0\le P_M\le 1$ and $|P_M'|\le 16+4\pi|M|$.
--
--   **Noise.** For $a\ge0$ define the **comb noise**
--   $$q(e)=\frac1Z\,\operatorname{sech}(e)\,\big(1+a\,(P_M(e)+P_M(-e))\big),\qquad Z=\int_{\mathbb R}\operatorname{sech}(e)\,\big(1+a\,(P_M(e)+P_M(-e))\big)\,de .$$
--   It is a symmetric $C^1$ probability density. For $aM\ne0$ it is not log-concave.
--
--   **Prior.** Let $p$ be a positive, bounded, differentiable probability density, symmetric about $\mu\in(0,1)$, with
--   $$|p'(t)|\le\big(S+g(t)\big)\,p(t)\qquad\text{for all }t,$$
--   where $S\ge0$ and $g\ge0$ is integrable with $\int g\le G_0$.
--
--   **Statement.** If the noise level $\varsigma>0$ satisfies
--   $$S\varsigma\le\frac{1}{64(1+2a)^2}\qquad\text{and}\qquad G_0\le\frac{1}{768(1+2a)^4},$$
--   then the regime game with prior $p$ and noise density $q$ satisfies Assumption 3 at noise level $\varsigma$.
--
--   The smallness conditions do not depend on the frequency $M$. This makes the comb noise a convenient test case for Theorem 2 (p. 22): Assumption 3 holds uniformly in $M$, while the correlation between the comb in the noise and wiggles of matching frequency in the prior can be made as strong as desired.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20 (and footnote 21): Assumption 3 holds for a non-log-concave "comb" noise density, the hyperbolic secant modulated by a symmetric pair of comb packets of frequency M supported in 1/4 < |e| < 3/4, whenever the prior is regular at the scale ς. -/
theorem assumption_3_comb_noise (a M : ℝ) (ha : 0 ≤ a)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    let P : ℝ → ℝ := fun x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let Z : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (P e + P (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (P e + P (-e))) / Z
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
