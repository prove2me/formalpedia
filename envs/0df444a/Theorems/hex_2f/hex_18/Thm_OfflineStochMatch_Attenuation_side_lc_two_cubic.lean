-- Prove2me | Theorems.hex_2f.hex_18.Thm_OfflineStochMatch_Attenuation_side_lc_two_cubic
-- name    : OfflineStochMatch.Attenuation.side_lc_two_cubic
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T15:12:33.757301+00:00
-- url     : https://prove2.me/theorems/2f18b2c7-a1e9-575e-9d8f-1169101a0b50
-- title:
--   Patience-two local inequality, cubic polynomial form
-- statement:
--   This is a polynomial form of the patience-two local inequality `side_lc_two_U`. The moment exponential $U$ in the main term is replaced by its cubic lower bound, and in the kill tails by a two-moment upper bound.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$, and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,1/R\}$ and $\Theta=cR$, and assume $\sum_fp_f\kappa_f+(1-c)R\le1$. Write $m_k=\sum_{g\in D}a_g^k$, and for $v\in[0,1]$ define
--
--   $$L(v)=vK-\sum_{k=1}^{6}\frac{m_k}{k}v^k,\qquad H(v)=\sum_{f\in D}r_f\sum_{k=1}^{6}a_f^kv^{k-1},\qquad P_3(x)=1+x+\frac{x^2}{2}+\frac{x^3}{6}.$$
--
--   Then
--
--   $$
--   \begin{aligned}
--   0\le{}&\int_0^1e^{-vK}H(v)\,P_3\big(L(v)\big)\,dv-\sum_{f\in D}p_fa_f\int_0^1e^{-vm_1-v^2m_2/2}\,\frac{(va_f)^6}{1-va_f}\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** The moment exponential $U(v)=\exp(-\sum_{k\le6}m_kv^k/k)$ factors as $U=e^{-vK}e^{L}$. One has $e^x\ge P_3(x)$ for every real $x$, and $U(v)\le e^{-vm_1-v^2m_2/2}$. Together with the identity
--
--   $$1-U(1)-\sum_fp_fa_f\int_0^1\frac{U(v)}{1-va_f}\,dv=\int_0^1U H-\sum_fp_fa_f\int_0^1U(v)\frac{(va_f)^6}{1-va_f}\,dv,$$
--
--   this shows that the present inequality implies `side_lc_two_U`. The statement contains only $e^{-vK}$, a Gaussian-type tail factor and polynomials in $v$ whose coefficients are power sums over the edges. Numerically, the right-hand side divided by $\sum_fa_f^2$ is at least about $0.0127$ on finite configurations (adversarial search), and agrees with the exact value in the many-small-edges limit.
--
--   **Formalization Note** $R$, $c$, $K$, $\Theta$ and the functions $L$, $H$ are passed as variables together with their defining equations; sums over $k$ are written over $k<6$ with exponent $k+1$. If $p_f=0$ and $a_f=1$ the tail integrand is not integrable, but its coefficient $p_fa_f$ is then $0$.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_cubic {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (L H : ℝ → ℝ)
    (hL : ∀ v, L v = v * K - ∑ k ∈ Finset.range 6, v ^ (k + 1) * (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
    (hH : ∀ v, H v = ∑ f ∈ D, (1 - p f) * ∑ k ∈ Finset.range 6, a f ^ (k + 1) * v ^ k) :
    0 ≤ (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * H v * (1 + L v + L v ^ 2 / 2 + L v ^ 3 / 6))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-(v * ∑ g ∈ D, a g) - v ^ 2 * (∑ g ∈ D, a g ^ 2) / 2) * (v * a f) ^ 6
            / (1 - v * a f))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
