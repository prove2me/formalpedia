-- Prove2me | Theorems.hex_1f.hex_c6.Thm_DynPrincipalAgent_HJB_lemma_4_7_small_ball_sqrt
-- name    : DynPrincipalAgent.HJB.lemma_4_7_small_ball_sqrt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:01:31.738197+00:00
-- url     : https://prove2.me/theorems/1fc68952-589a-5969-b5f3-cdfb462fb502
-- title:
--   Lemma 4.7 (proof): $\mathbb P(\inf_{[t,t+\delta]}(B_s-B_t)>-K\delta)\le K\sqrt\delta$
-- statement:
--   Let $(X_s)_{s\ge0}$ be a standard real Brownian motion on a probability space $(\Omega,\mathcal F,\mathbb P)$, and fix $t\ge0$, $\delta>0$, $K\ge0$. Then
--   $$
--   \mathbb P\Big(\inf_{t\le s\le t+\delta}\big(X_s-X_t\big)>-K\delta\Big)\ \le\ K\sqrt\delta .
--   $$
--
--   This is the last inequality in the proof of Lemma 4.7: with $C$ the constant collecting the drift bound $\int_t^s|f(\theta;r,C_0)+\tilde H(\theta;r,1)|\,dr\le C\delta$ and the barrier oscillation $x-\underline L^\theta_s\le(1+\Lambda_1)\delta$, the probability that the agent's continuation value stays above the lower barrier during $[t,t+\delta]$ under $\mathbb P^{\theta,1}$ (where $B^{\theta,1}$ is a Brownian motion) is at most $C\sqrt\delta$. This yields $u_0(t)-J_1(\theta;t,x,\eta^{\theta;t,x},Z^{\theta;t,x})\le C\rho_0(\delta)$ in (4.14).
--
--   **Formalization Note** Brownian motion is Mathlib's `IsBrownianReal`. The event is written with "for all $s\in[t,t+\delta]$, $X_s-X_t>-K\delta$", which contains the infimum event, so the stated bound implies the displayed one. It follows from the bound $2a/\sqrt{2\pi\delta}$ with $a=K\delta$, since $2/\sqrt{2\pi}\le1$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Lemma 4.7 (Appendix, pp. 42-43), last display: "P^{θ,1}( inf_{t≤s≤t+δ} [B^{θ,1}_s − B^{θ,1}_t] > −Cδ ) ≤ C√δ". The bound 2a/√(2πδ) is the reflection-principle computation P(max_{[0,δ]} W < a) = P(|W_δ| < a) for a standard Brownian motion W.

import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_small_ball_sqrt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (K : ℝ)
    (hK : 0 ≤ K) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < X s ω - X t ω} ≤ K * Real.sqrt δ := by sorry
end DynPrincipalAgent.HJB
