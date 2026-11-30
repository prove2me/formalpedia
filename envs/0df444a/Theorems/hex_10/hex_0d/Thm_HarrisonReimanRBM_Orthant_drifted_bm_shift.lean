-- Prove2me | Theorems.hex_10.hex_0d.Thm_HarrisonReimanRBM_Orthant_drifted_bm_shift
-- name    : HarrisonReimanRBM.Orthant.drifted_bm_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:58.290735+00:00
-- url     : https://prove2.me/theorems/100dd709-6f82-5900-a80c-d6550e40c53c
-- title:
--   Time shift of a drifted Brownian motion
-- statement:
--   Let $\xi$ be a $K$-dimensional Brownian motion started at $0$ with drift vector $b$ and covariance matrix $A$ on a probability space $(\Omega,\mathcal F,P)$, in the sense of `Reiman84.QueueLength.IsDriftedBM` (continuous paths on $[0,\infty)$, $\xi(0)=0$, independent increments over consecutive intervals, and Gaussian increments $\xi(t)-\xi(s)$ with mean $(t-s)b$ and covariance $(t-s)A$). Fix $s\ge0$. Then the process
--
--   $$W(u)=\xi(s+u)-\xi(s),\qquad u\in\mathbb R,$$
--
--   is again a Brownian motion started at $0$ with drift $b$ and covariance $A$.
--
--   This is the time-homogeneity of Brownian motion used in the proof of Corollary 1(c): the post-$s$ increments of the driving Brownian motion form a Brownian motion with the same parameters.
-- source:
--   Harrison & Reiman, Reflected Brownian Motion on an Orthant, Ann. Probab. 9(2) (1981) 302-308, https://doi.org/10.1214/aop/1176994471, p. 305, proof of Corollary 1

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

namespace HarrisonReimanRBM.Orthant

open MeasureTheory ProbabilityTheory Reiman84.QueueLength

theorem drifted_bm_shift {K : ℕ} (b : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ → Fin K → ℝ)
    (hξ : IsDriftedBM b A P ξ) (s : ℝ) (hs : 0 ≤ s) :
    IsDriftedBM b A P (fun ω u => ξ ω (s + u) - ξ ω s) := by sorry

end HarrisonReimanRBM.Orthant
