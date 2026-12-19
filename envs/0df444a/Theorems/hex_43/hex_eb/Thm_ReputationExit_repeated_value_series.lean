-- Prove2me | Theorems.hex_43.hex_eb.Thm_ReputationExit_repeated_value_series
-- name    : ReputationExit.repeated_value_series
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:58:04.278431+00:00
-- url     : https://prove2.me/theorems/43eb8eb5-3a7f-5385-8429-2c87f3f29d6f
-- title:
--   Repeated value as a series: $\sum_t \delta^t f^{t+1} v = fv/(1-\delta f)$
-- statement:
--   This is the identity underlying the Stackelberg values of Luo, *Reputation in the Shadow of Exit*. On p. 9 (with $\delta=1$), and in Appendix B.2, p. 39, for a general discount factor, the value of committing to $c$ against the response $a$ is written as the series
--   $$\sum_{t=0}^{\infty}\delta^t f(a,c)^{t+1}v(a,c).$$
--   The model's definitions use its closed form. This theorem identifies the two.
--
--   Work in the reduced environment: a short-run response $r$ to the long-run action $c$ has survival probability $f(r,c)$ and expected flow payoff $\mathrm{pay}(r,c)$, which equals $f(r,c)\,v(r,c)$ for a pure profile. Let $\delta\ge0$, $f(r,c)\ge0$ and $\delta f(r,c)<1$. Then the stream "survive $t$ periods, then collect $\mathrm{pay}$" is summable, and
--   $$\sum_{t=0}^{\infty}\delta^t f(r,c)^t\,\mathrm{pay}(r,c)=\frac{\mathrm{pay}(r,c)}{1-\delta f(r,c)}=\mathrm{rv}_\delta(r,c).$$
--
--   For a pure profile the left side is exactly the source's $\sum_t\delta^t f^{t+1}v$. The identity justifies working with the closed form $fv/(1-\delta f)$ for $V_*(\delta)$, $V^*(\delta)$, $\underline V_0(\delta)$ and $\bar V_0(\delta)$ throughout the paper. The condition $\delta f<1$ holds in the model because survival probabilities are at most $1-\xi<1$ and $\delta\le1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2 definition of V_*, V^*, p. 9; Appendix B.2 definition of c*(δ), p. 39

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8: the value of repeating `(a,c)` forever, `∑_t δ^t f(a,c)^{t+1} v(a,c) = f v / (1 - δ f)` (p. 9 for δ = 1; Appendix B.2, p. 39 for δ < 1). -/
theorem repeated_value_series {R Y : Type*} (E : Env R Y) (δ : ℝ) (r : R) (c : E.C)
    (hδ : 0 ≤ δ) (hs : 0 ≤ E.surv r c) (hlt : δ * E.surv r c < 1) :
    HasSum (fun t : ℕ => δ ^ t * E.surv r c ^ t * E.pay r c) (E.repeatedValue δ r c) ∧
    ∑' t : ℕ, δ ^ t * E.surv r c ^ t * E.pay r c = E.repeatedValue δ r c := by sorry

end ReputationExit
