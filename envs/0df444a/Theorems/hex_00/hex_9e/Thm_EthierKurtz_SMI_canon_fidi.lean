-- Prove2me | Theorems.hex_00.hex_9e.Thm_EthierKurtz_SMI_canon_fidi
-- name    : EthierKurtz.SMI.canon_fidi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:31:00.509191+00:00
-- url     : https://prove2.me/theorems/009ea066-a99f-4862-9969-070e3cb6cb06
-- title:
--   Finite-dimensional convergence of the partial-sum process of a mixing stationary sequence
-- statement:
--   Let $\mu$ satisfy `CanonHyp μ δ` (the hypotheses of Theorem 3.1 of Ethier–Kurtz, Chapter 7, in canonical coordinates), let $\sigma^2$ be the long-run variance `canonVar μ`, and let
--
--   $$
--   X_n(t)=\frac1{\sqrt{n+1}}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k .
--   $$
--
--   For every finite family of times $t_1,\dots,t_q\ge0$, the random vectors $\big(X_n(t_1),\dots,X_n(t_q)\big)$ converge in distribution to the centered Gaussian law on $\mathbb R^q$ with covariance matrix
--
--   $$
--   \Sigma_{ij}=\sigma^2\min(t_i,t_j),
--   $$
--
--   which is the law of $(\sigma B(t_1),\dots,\sigma B(t_q))$ for a standard Brownian motion $B$. This is the finite-dimensional half of the invariance principle.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1, pp. 350–351 (finite-dimensional part of the conclusion)

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_fidi (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (q : ℕ) (t : Fin q → ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) x => WithLp.toLp 2 (fun i : Fin q => canonX n (t i) x))
      atTop id (fun _ => μ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
        (Matrix.of fun i j : Fin q => canonVar μ * min (t i : ℝ) (t j))) := by sorry

end EthierKurtz.SMI
