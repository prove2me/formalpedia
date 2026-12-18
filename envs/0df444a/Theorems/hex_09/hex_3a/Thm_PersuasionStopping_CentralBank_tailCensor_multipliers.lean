-- Prove2me | Theorems.hex_09.hex_3a.Thm_PersuasionStopping_CentralBank_tailCensor_multipliers
-- name    : PersuasionStopping.CentralBank.tailCensor_multipliers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:46:51.507205+00:00
-- url     : https://prove2.me/theorems/093a80c5-80ba-5400-9248-90fd267136f4
-- title:
--   Lagrange multipliers certifying the tail-censorship policy (FOC-C and complementary slackness)
-- statement:
--   In the central-bank–investor problem ($U(m,t)=e^{-rt}\max\{m,\tfrac12\}$, $V(m,t)=(m-\underline\theta)t$, $r>0$, $\underline\theta\in[0,1)$, prior density continuous and positive on $[0,1]$), let $(\alpha,\beta)$ solve the ODE pair (2) on $[0,T^*]$. Assume $T^*>0$, $\alpha(T^*)=0$, $\beta(T^*)=1$ and $\beta(0)=\beta_0\ge\underline\theta$. Assume also that $\beta_0=\underline\theta$, or $\alpha(0)=\tfrac12$, or $\beta_0=\tfrac12$. Let $\bar T\ge T^*$ and let $g$ be the tail-censorship belief-time distribution. Then there exist:
--
--   1. a finite multiplier $\Lambda$ on $[0,\bar T)$;
--   2. a convex function $\Gamma$, continuous on $[0,1]$, together with its second-derivative measure $\nu=d^2\Gamma$;
--   3. a continuation-mean selection $\hat m$ with subgradients $s$ of $U(\cdot,\tau)$;
--
--   such that the continuum first-order condition (FOC-C) holds, $l_{g,\Lambda,\Gamma}\le0$ on $[0,1]\times[0,\bar T]$ with equality on the support of $g$, and complementary slackness $L(g,\Lambda,\Gamma)=\mathbb E_g[V]$ holds.
--
--   In the source, $\Lambda(t)=\frac{\beta(t)-\underline\theta}{r\beta(t)}e^{rt}$ for $0<t\le T^*$ and $\frac{1-\underline\theta}{r}e^{rt}$ for $t>T^*$. Together with Theorem 5, this certifies that tail-censorship solves (R1).
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, proof of Theorem 6, Appendix D.2, pp. 46-49 (Cases 1-3)

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace CentralBank

theorem tailCensor_multipliers (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r)
    (hθ : θlow ∈ Ico (0 : ℝ) 1) (hdens : IsRegularDensity dens) (Tstar β0 : ℝ) (hT : 0 < Tstar)
    (α β : ℝ → ℝ) (hsol : IsODE2Solution dens r Tstar β0 α β) (hβ0 : θlow ≤ β0)
    (hcase : β0 = θlow ∨ α 0 = 1 / 2 ∨ β0 = 1 / 2) (Tbar : ℝ) (hTbar : Tstar ≤ Tbar) :
    ∃ (Λ ν : Measure ℝ) (Γ mhat s : ℝ → ℝ),
      (model Tbar r θlow dens).IsMultiplier Λ ∧ ConvexOn ℝ (Icc 0 1) Γ ∧
      ContinuousOn Γ (Icc 0 1) ∧ ContModel.IsSecondDerivMeasure Γ ν ∧
      (model Tbar r θlow dens).IsSelectionC (tailCensor dens α β Tstar) Λ mhat s ∧
      (model Tbar r θlow dens).FOCC (tailCensor dens α β Tstar) Λ Γ mhat s ∧
      (model Tbar r θlow dens).ComplSlackC (tailCensor dens α β Tstar) Λ ν := by sorry

end CentralBank

end PersuasionStopping
