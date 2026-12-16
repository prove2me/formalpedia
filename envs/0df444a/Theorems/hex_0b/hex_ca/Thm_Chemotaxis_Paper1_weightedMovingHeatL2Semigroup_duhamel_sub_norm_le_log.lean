-- Prove2me | Theorems.hex_0b.hex_ca.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
-- name    : Chemotaxis.Paper1.weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:28:15.179299+00:00
-- url     : https://prove2.me/theorems/0bca51c5-e393-58f3-876e-b24c22525fb4
-- title:
--   Conditional logarithmic time increment estimate for the moving weighted heat history
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and frame speed, and put $b=c-2\eta$ and $\lambda=\eta^2-c\eta$. On real $L^2(\mathbb R)$ with Lebesgue measure, let $S_u$ for positive lag $u$ be the heat operator with kernel $e^{\lambda u}g_u(x+bu-y)$, where $x,y\in\mathbb R$ are spatial variables and $g_u(w)=(4\pi u)^{-1/2}\exp(-w^2/(4u))$ is the Gaussian at displacement $w$. At zero lag $S_u$ is the identity, and at negative lags it is zero.
--
--   This conditional estimate assumes real times $a<R$ and $a\le s\le t\le R$ with $\delta=t-s>0$ and $a\le s-\delta$. Set $h=R-a$ and let $K\ge0$ be real. Assume the $L^2(\mathbb R)$-valued forcing $F$ on real times satisfies $\|F(q)\|_2\le K$ for every $q\in[a,R]$. Assume that $q\mapsto S_{t-q}F(q)$ and $q\mapsto S_{s-q}F(q)$ are Bochner integrable over $[a,t]$ and $[a,s]$, respectively. Write $J_h=e^{|\lambda|h}\bigl(5\sqrt{2}/2+|b|\sqrt h/\sqrt\pi+|\lambda|h\bigr)$ for the horizon-dependent generator coefficient. With $\|\cdot\|_2$ denoting the $L^2$ norm and $\log$ the natural logarithm,
--
--   $$
--   \left\|\int_a^t S_{t-q}F(q)\,dq-\int_a^s S_{s-q}F(q)\,dq\right\|_2\le 3e^{|\lambda|h}K\delta+J_hK\delta\log\!\left(\frac{s-a}{\delta}\right).
--   $$
--
--   The estimate bounds the difference of the two undifferentiated Duhamel histories by a linear term and a logarithmic term whose argument is the ratio of the elapsed time at $s$ to the increment $\delta$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDuhamelHolder.lean, lines 90-252, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
    {eta c a R s t K : ℝ}
    (haR : a < R) (_hK : 0 ≤ K)
    (has : a ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s) (hfar : a ≤ s - (t - s))
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (s - q) (F q))
      volume a s) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ ≤
      3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K * (t - s) +
        weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          (t - s) * Real.log ((s - a) / (t - s)) := by sorry
