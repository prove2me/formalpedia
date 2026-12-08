-- Prove2me | Theorems.hex_11.hex_47.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_ibp_big
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_ibp_big
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T18:20:33.211688+00:00
-- url     : https://prove2.me/theorems/1147d411-e820-57c7-8554-73ca92f55917
-- title:
--   Patience-two step lemma, IBP form: case $a_f>10^{-5}$
-- statement:
--   This is the **non-infinitesimal case** of `side_lc_two_step_ibp`, the integration-by-parts form of the patience-two Poissonization step lemma. It is the same inequality under the extra assumption that the largest edge is not tiny:
--   $$a_f>10^{-5}.$$
--   The complementary regime $a_f\le10^{-5}$ is settled for every $R\le 3/2$ by a second-order expansion in $a_f$. For $R\le1$ the leading coefficient is a positive combination of $J_0,J_1,J_2$. For $R>1$ the first-order overload slack $(1-c)\,r\kappa J_0$ absorbs the change of that coefficient.
--
--   **Setting.** As in `side_lc_two_step`: a finite edge set $D$ with $p_g\in[0,1]$, $0\le a_g\le e^{-p_g/2}$, $r_g=1-p_g$, $q_g=1-p_ga_g/2$, $\kappa_g=a_g/q_g$ and $\dot\kappa_g=a_g(1-a_g)/q_g^2$. There is a Poisson cloud of masses $0\le R_c\le K_c$, and the totals are
--   $$K=\sum_{g\in D}\kappa_g+K_c,\qquad R=\sum_{g\in D}r_g\kappa_g+R_c.$$
--   Put $c=\min\{1,1/R\}$ and $\Theta=cR$. Assume the budget condition $\sum_Dp_g\kappa_g+(K_c-R_c)+(1-c)R\le 1$, $R\le 3/2$, and $a_f>10^{-5}$. Fix $f\in D$ with $a_f$ maximal, and write $a=a_f$, $p=p_f$, $r=r_f$, $\kappa=\kappa_f$, $J_k=\int_0^1v^ke^{-vK}\,dv$.
--
--   For $v\in[0,1]$ define the rest's survival function and $p$-mass function
--   $$\Phi(v)=e^{-vK_c}\prod_{g\in D\setminus f}(1-va_g),\qquad \widetilde\Pi(v)=(K_c-R_c)\prod_{g\in D\setminus f}(1-va_g)+\sum_{g\in D\setminus f}p_ga_g\prod_{h\in D\setminus\{f,g\}}(1-va_h),$$
--   and put $\beta(v)=1-va-e^{-v\kappa}$. Then
--   $$
--   \begin{aligned}
--   0\le{}&-\Phi(1)\,(1-a-e^{-\kappa})+p\int_0^1\Phi(v)\big(\kappa e^{-v\kappa}-a\big)\,dv-\int_0^1e^{-vK_c}\,\widetilde\Pi(v)\,\beta(v)\,dv\\
--   &+(\kappa-a)(J_0+\Theta J_1)-(\kappa-\dot\kappa)\big(J_1+\Theta J_2-c\,rJ_1\big)+(1-c)\,r\kappa\,J_0 .
--   \end{aligned}
--   $$
--
--   **Role.** The right-hand side equals the right-hand side of `side_lc_two_step`. The two are related by an integration by parts: the rest's $r$-weighted term satisfies $e^{-vK_c}(R_c\prod+S)=-\Phi'-e^{-vK_c}\widetilde\Pi$, while $\beta(0)=0$ and $\beta'=\kappa e^{-v\kappa}-a$. In the tight regime (rest edges with $p_g\approx0$ and a cloud with $K_c\approx R_c$) the term $\widetilde\Pi$ vanishes. The inequality then involves the rest only through the log-concave, decreasing function $\Phi$.
--
--   **Numerical evidence.** This is the same quantity as in `side_lc_two_step`: its minimum divided by $a_f^2$ is about $0.0031$ for $R\le 3/2$. Dropping the part of the $\widetilde\Pi$ integral where $\beta<0$ makes the inequality false (about $-0.013\,a_f^2$ with large $K_c-R_c$), so that part is needed.
--
--   **Formalization Note.** $D\setminus f$ is `D.erase f`, $D\setminus\{f,g\}$ is `(D.erase f).erase g`, maximality of $a_f$ is `hmax`, and the extra case assumption is `hbig`.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); case a_f > 1e-5 of side_lc_two_step_ibp in this mission's decomposition (the complementary small-edge case is proved in the sketches for side_lc_two_step_ibp and side_lc_two_step_ibp_large)

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_ibp_big {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2)
    (hbig : 1 / 100000 < a f) :
    0 ≤ -(Real.exp (-Kc) * (∏ g ∈ D.erase f, (1 - a g))) *
          (1 - a f - Real.exp (-(a f / (1 - p f * a f / 2))))
      + p f * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ D.erase f, (1 - v * a g)) *
          (a f / (1 - p f * a f / 2) * Real.exp (-(v * (a f / (1 - p f * a f / 2)))) - a f))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ D.erase f, (1 - v * a g))
            + ∑ g ∈ D.erase f, p g * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
          (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by sorry

end OfflineStochMatch.Attenuation
