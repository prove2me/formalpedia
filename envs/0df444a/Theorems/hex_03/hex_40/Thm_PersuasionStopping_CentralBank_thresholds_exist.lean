-- Prove2me | Theorems.hex_03.hex_40.Thm_PersuasionStopping_CentralBank_thresholds_exist
-- name    : PersuasionStopping.CentralBank.thresholds_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:49:29.842487+00:00
-- url     : https://prove2.me/theorems/034020f0-2884-5c87-969c-e30a220064fb
-- title:
--   Existence of tail-censorship thresholds solving the ODE pair (2)
-- statement:
--   Let $r>0$ and $\underline\theta\in[0,1)$. Let the prior on $[0,1]$ have a density $\mu$ that is continuous and positive on $[0,1]$, with CDF $M$. Then there exist $T^*>0$, a threshold
--   $$\theta^*\in\Big[\tfrac12,\ \frac{1+\mathbb E[\theta\,1\{\theta<1/2\}]}{1+M(1/2)}\Big],$$
--   and functions $\alpha,\beta$ on $[0,T^*]$ with the following properties. Both are continuous, $\alpha$ is nonincreasing, $\beta$ is nondecreasing, and $\alpha\le\tfrac12\le\beta$. On $(0,T^*)$ we have $\alpha<\tfrac12$ and the ODE pair (2) holds:
--   $$\alpha'(t)=-\frac{M(\alpha(t))+1-M(\beta(t))}{\mu(\alpha(t))(1/2-\alpha(t))}\,r\,\beta(t),\qquad \beta'(t)=\frac{\beta(t)-\alpha(t)}{1/2-\alpha(t)}\,r\,\beta(t).$$
--   The boundary conditions are $\alpha(T^*)=0$, $\beta(T^*)=1$ and $\beta(0)=\max\{\underline\theta,\theta^*\}$. Moreover, one of the following holds: $\beta(0)=\underline\theta$, or $\alpha(0)=\tfrac12$, or $\beta(0)=\tfrac12$.
--
--   These are the three cases of the source's proof of Theorem 6. The thresholds are obtained by running the time-reversed system (8) from $(a,b)=(0,1)$ until $b$ reaches $\max\{\underline\theta,\tfrac12\}$ or $a$ reaches $\tfrac12$.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, Theorem 6 (p. 19), Lemma 8 and the proof of Theorem 6 (Appendix D.2, pp. 45-47)

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace CentralBank

theorem thresholds_exist (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : IsRegularDensity dens) :
    ∃ Tstar : ℝ, 0 < Tstar ∧
      ∃ θstar ∈ Icc (1 / 2 : ℝ)
          ((1 + ∫ θ in Iio (1 / 2 : ℝ), θ ∂(priorOf dens)) / (1 + cdfOf dens (1 / 2))),
        ∃ α β : ℝ → ℝ, IsODE2Solution dens r Tstar (max θlow θstar) α β ∧
          (max θlow θstar = θlow ∨ α 0 = 1 / 2 ∨ max θlow θstar = 1 / 2) := by sorry

end CentralBank

end PersuasionStopping
