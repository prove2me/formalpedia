-- Prove2me | Theorems.hex_1f.hex_d4.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_hi
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_hi
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T20:04:50.437734+00:00
-- url     : https://prove2.me/theorems/1fd4da95-01fa-5e58-b631-1586549d0267
-- title:
--   Patience-two envelope inequality: endpoints for $R>1$
-- statement:
--   This is the **over-loaded endpoint case** ($R>1$) of the four-parameter envelope inequality `side_lc_two_step_env`, with the envelope integrand replaced by the mixture $\mathcal M$ (`stepEnvMix`) of its two branches.
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $J_k=\int_0^1v^ke^{-vK}\,dv$. Assume $K\le2$ and put
--   $$R_1=\min\{3/2,\ K-p\kappa\},\qquad R_m=\frac{1+R_1}{2},$$
--   assuming $R_1>1$. For each of the four pairs
--   $$(X,R_{\mathrm{ref}})\in\Big\{\big(1,\tfrac{1+R_m}{2}\big),\ \big(R_m,\tfrac{1+R_m}{2}\big),\ \big(R_m,\tfrac{R_m+R_1}{2}\big),\ \big(R_1,\tfrac{R_m+R_1}{2}\big)\Big\}$$
--   the claim is
--   $$
--   0\le\int_0^1\mathcal M(a,p,K,X,R_{\mathrm{ref}},v)\,dv+(\kappa-a)(J_0+J_1)-(\kappa-\dot\kappa)\Big(J_1+J_2-\frac{r}{X}J_1\Big)+\Big(1-\frac1X\Big)r\kappa J_0 .
--   $$
--   Here $\mathcal M$ uses the coupled branch where it beats the decoupled one at $R_{\mathrm{ref}}$ (and $v\bar a\le0.99$), and the decoupled branch elsewhere.
--
--   **Role.** For $R>1$ we have $c=1/R$ and $\Theta=1$. On each of $[1,R_m]$ and $[R_m,R_1]$ the left side, with the branch choice frozen at the midpoint, is concave in $X$: the mixture is concave in $X$, and the correction is a constant plus a nonpositive multiple of $1/X$. So it suffices to check the four endpoint evaluations. Numerically the minimum divided by $a^2$ is about $0.0013$.
--
--   **Formalization Note.** The four cases are the disjunction `hX`. The correction terms are written with explicit integrals.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); concavity-in-R reduction of side_lc_two_step_env in this mission's decomposition

import Mathlib
import Definitions.hex_f7.hex_1e.Def_stepEnvBranches

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_hi (a p K R1 X Rref : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2))) (hK2 : K ≤ 2)
    (hR1 : R1 = min (3 / 2) (K - p * (a / (1 - p * a / 2)))) (h1 : 1 < R1)
    (hX : (X = 1 ∧ Rref = (3 + R1) / 4) ∨ (X = (1 + R1) / 2 ∧ Rref = (3 + R1) / 4) ∨
      (X = (1 + R1) / 2 ∧ Rref = (1 + 3 * R1) / 4) ∨ (X = R1 ∧ Rref = (1 + 3 * R1) / 4)) :
    0 ≤ (∫ v in (0 : ℝ)..1, stepEnvMix a p K X Rref v)
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v))
              - 1 / X * (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - 1 / X) * (1 - p) * (a / (1 - p * a / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by sorry

end OfflineStochMatch.Attenuation
