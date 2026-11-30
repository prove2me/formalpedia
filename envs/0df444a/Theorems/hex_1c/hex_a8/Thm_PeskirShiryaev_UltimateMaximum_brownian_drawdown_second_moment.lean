-- Prove2me | Theorems.hex_1c.hex_a8.Thm_PeskirShiryaev_UltimateMaximum_brownian_drawdown_second_moment
-- name    : PeskirShiryaev.UltimateMaximum.brownian_drawdown_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:46:16.371038+00:00
-- url     : https://prove2.me/theorems/1ca896bd-29d7-4f0a-99d1-e19e26d2a43c
-- title:
--   Second moment of the drawdown started from level $d$
-- statement:
--   Let $W=(W_t)_{t\ge 0}$ be a standard Brownian motion on a probability space $(\Omega,\mathcal F,P)$ with everywhere continuous paths, and let $S_u=\max_{0\le s\le u}W_s$ be its running maximum. For every level $d\ge 0$ and every time $u\ge 0$, the random variable $(\max(d,S_u)-W_u)^2$ is integrable and
--
--   $$\mathbb E\big(\max(d,S_u)-W_u\big)^2=d^2+u.$$
--
--   The quantity $\max(d,S_u)-W_u$ is the drawdown at time $u$ of a Brownian motion whose past maximum (relative to its current position) was already $d$ at time $0$. The identity says that the squared drawdown grows in mean exactly like elapsed time; by the Markov property it implies that $D_t^2-t$ is a martingale for the drawdown $D_t=S_t-B_t$, which yields $\mathbb E D_\tau^2=\mathbb E\tau$ for bounded stopping times (the analogue of $\mathbb E|B_\tau|^2=\mathbb E\tau$ in Eq. (30.1.10)). It is a consequence of the reflection principle (Lévy's theorem $S-W\overset{law}{=}|W|$).
--
--   **Formalization Note** The running maximum is `maximum W u`, the supremum of $W_s$ over $s\le u$; time is $\mathbb R_{\ge 0}$.
-- source:
--   Peskir & Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Section 30.1, p. 442-443 (Eq. (30.1.10) and the passage from S-B to |B| via Lévy's theorem); Revuz & Yor, Continuous Martingales and Brownian Motion, Ch. VI, Thm. 2.3 (Lévy).

import Mathlib
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PeskirShiryaev.UltimateMaximum
theorem brownian_drawdown_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (fun t => W t ω)) (d : ℝ) (hd : 0 ≤ d) (u : ℝ≥0) :
    Integrable (fun ω => (max d (maximum W u ω) - W u ω) ^ 2) P ∧
    ∫ ω, (max d (maximum W u ω) - W u ω) ^ 2 ∂P = d ^ 2 + u := by sorry

end PeskirShiryaev.UltimateMaximum
