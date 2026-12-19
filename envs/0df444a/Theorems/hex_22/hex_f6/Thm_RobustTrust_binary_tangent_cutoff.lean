-- Prove2me | Theorems.hex_22.hex_f6.Thm_RobustTrust_binary_tangent_cutoff
-- name    : RobustTrust.binary_tangent_cutoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:44:52.12525+00:00
-- url     : https://prove2.me/theorems/22f61c50-29a3-5852-a2e0-ddd6457f6bf7
-- title:
--   The cutoff $b(\underline\mu,\bar\mu)$ is the intersection of the supporting lines
-- statement:
--   Binary state; beliefs are written $x\in[0,1]$ (probability of state $1$). Let $D$ be an admissible decision problem whose indirect utility $U(x)$ is $C^2$ on $[0,1]$ with $U''>0$ on $(0,1)$. Let $0<\underline\mu<\bar\mu<1$, and let $\hat\sigma_{\underline\mu}$, $\hat\sigma_{\bar\mu}$ be private strategies that are Bayes-optimal at $\underline\mu$ and at $\bar\mu$. Let
--   $$b(\underline\mu,\bar\mu)=\frac{\int_{\underline\mu}^{\bar\mu}xU''(x)\,dx}{\int_{\underline\mu}^{\bar\mu}U''(x)\,dx}$$
--   be the cutoff (7). Then for every belief $x\in[0,1]$:
--   1. if $x\le b(\underline\mu,\bar\mu)$, then $U(\hat\sigma_{\bar\mu},x)\le U(\hat\sigma_{\underline\mu},x)$;
--   2. if $x\ge b(\underline\mu,\bar\mu)$, then $U(\hat\sigma_{\underline\mu},x)\le U(\hat\sigma_{\bar\mu},x)$.
--
--   In words: $b$ is the intersection point of the supporting lines of $U$ at $\underline\mu$ and $\bar\mu$, so a misaligned adviser with belief below $b$ prefers to induce the action of the upper endpoint and one with belief above $b$ prefers the lower endpoint. This is the computation in the proof of Lemma 1 (Appendix A.5), stated for interior endpoints.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 1, p. 25 (PDF 26), proof Appendix A.5, p. 60 (PDF 61): b is the intersection of the supporting lines to U at the endpoints; integration by parts gives (7)

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem binary_tangent_cutoff (D : DecisionProblem (Fin 2)) (hD : D.IsAdmissible)
    (hC2 : ContDiffOn ℝ 2 (binU D) (Icc 0 1))
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv (binU D) x)
    (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1) (σl σh : PrivStrat D)
    (hσl : IsBayesOptimal D (binBelief lo) σl) (hσh : IsBayesOptimal D (binBelief hi) σh)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x ≤ cutoffB (secondDeriv (binU D)) lo hi →
        privPayoff D σh (binBelief x) ≤ privPayoff D σl (binBelief x)) ∧
      (cutoffB (secondDeriv (binU D)) lo hi ≤ x →
        privPayoff D σl (binBelief x) ≤ privPayoff D σh (binBelief x)) := by sorry

end RobustTrust
