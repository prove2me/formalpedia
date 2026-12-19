-- Prove2me | Theorems.hex_07.hex_73.Thm_ReputationExit_assumption_3_comb_wiggle_prior
-- name    : ReputationExit.assumption_3_comb_wiggle_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:52:40.56706+00:00
-- url     : https://prove2.me/theorems/0773f7c8-cb4a-56bd-bee9-d3aff2be75f5
-- title:
--   Assumption 3 for priors with comb wiggles at all scales
-- statement:
--   Assumption 3 of Luo, *Reputation in the Shadow of Exit* (p. 20) for a prior that wiggles at infinitely many scales, observed through the tail comb noise.
--
--   **Noise.** For $M\in\mathbb R$ let
--   $$P_M(x)=\max\{1-16(x-\tfrac12)^2,0\}^2\,\max\{\cos(2\pi Mx),0\}^2 ,$$
--   a $C^1$ comb packet supported in $(\tfrac14,\tfrac34)$. For $a,K\ge0$ put $F(x)=\sum_{n\ge0}P_{Ke^{2n}}(x-2n)$ and
--   $$q(e)=Z_q^{-1}\operatorname{sech}(e)\big(1+a(F(e)+F(-e))\big),$$
--   the tail comb noise.
--
--   **Prior wiggles.** Fix an amplitude $A\ge0$, a point $\theta_s$, and scales $s_k>0$ with $s_{k+1}(2k+5)\le s_k$. Define
--   $$W(\theta)=\sum_{k\ge0}A\,s_k\,P_{Ke^{2(k+1)}}\Big(\frac{\theta_s-\theta}{s_k}-2(k+1)\Big).$$
--   The $k$-th wiggle is a copy of the $(k+1)$-st noise packet, rescaled to the scale $s_k$. It sits at distance about $(2k+\frac52)s_k$ below $\theta_s$. Let $\widetilde W(\theta)=W(\theta)+W(2\mu-\theta)$.
--
--   **Prior.** Let $h$ be a positive, bounded, integrable, differentiable function, symmetric about $\mu\in(0,1)$, with $|h'|\le S\,h$ for some $S\ge0$. The prior is
--   $$p(\theta)=\frac{h(\theta)\big(1+\widetilde W(\theta)\big)}{\int h\,(1+\widetilde W)} .$$
--
--   **Statement.** Write $C_k=A\big(16+4\pi Ke^{2(k+1)}\big)$ and suppose $\sum_k C_k s_k$ converges with
--   $$2\sum_{k\ge0}C_k\,s_k\le\frac1{768(1+2a)^4}.$$
--   Then for every noise level $\varsigma>0$ with
--   $$S\varsigma\le\frac{1}{64(1+2a)^2},$$
--   the regime game with prior $p$ and noise density $q$ satisfies Assumption 3 at $\varsigma$.
--
--   The wiggles accumulate at $\theta_s$, where $p$ is differentiable but not continuously differentiable. The slope $|W'|$ is unbounded near $\theta_s$, and only its integral is small. Assumption 3 still holds at every small noise level, while each wiggle can resonate with the matching packet of the noise at the noise level $s_k$. This is the regularity regime relevant to the single-crossing step behind Theorem 2 (p. 22).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20: Assumption 3 holds for the tail comb noise and a prior `h (1 + W(θ) + W(2μ - θ)) / Z` whose wiggles `W` copy the noise packets at a sequence of scales `sc k → 0` accumulating at `θs`, at every noise level `ς` with `S ς` small. -/
theorem assumption_3_comb_wiggle_prior (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A θs : ℝ) (hA : 0 ≤ A) (sc : ℕ → ℝ) (hsc : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (ς : ℝ) (hς : 0 < ς) (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2)) :
    let P : ℝ → ℝ → ℝ := fun M x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let F : ℝ → ℝ := fun x => ∑' n : ℕ, P (K * Real.exp (2 * n)) (x - 2 * n)
    let Zq : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (F e + F (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (F e + F (-e))) / Zq
    let W : ℝ → ℝ := fun θ => ∑' k : ℕ, A * sc k *
      P (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ))) ((θs - θ) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    let Wt : ℝ → ℝ := fun θ => W θ + W (2 * mu - θ)
    let Z : ℝ := ∫ t, h t * (1 + Wt t)
    let p : ℝ → ℝ := fun θ => h θ * (1 + Wt θ) / Z
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
