-- Prove2me | Theorems.hex_36.hex_88.Thm_ReputationExit_assumption_3_tail_comb_noise
-- name    : ReputationExit.assumption_3_tail_comb_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:42:18.431122+00:00
-- url     : https://prove2.me/theorems/368887d1-6ef4-53e3-8b14-5050fa9376e7
-- title:
--   Assumption 3 for hyperbolic secant noise with tail comb packets
-- statement:
--   An explicit noise density for which Assumption 3 of Luo, *Reputation in the Shadow of Exit* (p. 20) holds. The density carries infinitely many comb packets whose frequencies grow without bound, so it is far from log-concave and its likelihood ratios are not monotone.
--
--   **Comb packets.** For a frequency $M\in\mathbb R$ let
--   $$P_M(x)=\big(\max\{1-16(x-\tfrac12)^2,\,0\}\big)^2\,\big(\max\{\cos(2\pi Mx),\,0\}\big)^2 .$$
--   The first factor is a $C^1$ bump supported on $(\tfrac14,\tfrac34)$, and the second is a $C^1$ comb of period $1/M$. For $K\ge0$ put
--   $$F(x)=\sum_{n\ge0}P_{Ke^{2n}}(x-2n).$$
--   The $n$-th packet is supported in $(2n+\tfrac14,\,2n+\tfrac34)$ and oscillates with frequency $Ke^{2n}$. The packets have disjoint supports, so the sum is locally finite and $0\le F\le1$.
--
--   **Noise.** For $a\ge0$ define the **tail comb noise**
--   $$q(e)=\frac1Z\,\operatorname{sech}(e)\,\big(1+a\,(F(e)+F(-e))\big),\qquad Z=\int_{\mathbb R}\operatorname{sech}(e)\,\big(1+a\,(F(e)+F(-e))\big)\,de .$$
--   It is a symmetric $C^1$ probability density. The packet frequencies grow like $e^{|e|}$ while the envelope $\operatorname{sech}(e)$ decays like $e^{-|e|}$. As a result $q'$ is bounded but does not decay at infinity.
--
--   **Prior.** Let $p$ be a positive, bounded, differentiable probability density, symmetric about $\mu\in(0,1)$, with
--   $$|p'(t)|\le\big(S+g(t)\big)\,p(t)\qquad\text{for all }t,$$
--   where $S\ge0$ and $g\ge0$ is integrable with $\int g\le G_0$.
--
--   **Statement.** If the noise level $\varsigma>0$ satisfies
--   $$S\varsigma\le\frac{1}{64(1+2a)^2}\qquad\text{and}\qquad G_0\le\frac{1}{768(1+2a)^4},$$
--   then the regime game with prior $p$ and noise density $q$ satisfies Assumption 3 at noise level $\varsigma$.
--
--   The conditions do not involve $K$. Because the packets sit at unboundedly many scales, a single noise density of this kind can resonate with prior wiggles placed at a whole sequence of noise levels $\varsigma_k\to0$. This makes it a natural test case for the single-crossing step behind Theorem 2 (p. 22).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20 (and footnote 21): Assumption 3 holds for a non-log-concave "tail comb" noise density: the hyperbolic secant modulated by symmetric comb packets, the n-th supported in 2n + 1/4 < |e| < 2n + 3/4 with frequency K e^{2n}, whenever the prior is regular at the scale ς. -/
theorem assumption_3_tail_comb_noise (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    let P : ℝ → ℝ → ℝ := fun M x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let F : ℝ → ℝ := fun x => ∑' n : ℕ, P (K * Real.exp (2 * n)) (x - 2 * n)
    let Z : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (F e + F (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (F e + F (-e))) / Z
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
