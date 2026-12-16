-- Prove2me | Theorems.hex_07.hex_03.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
-- name    : Chemotaxis.Paper1.weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:25.05088+00:00
-- url     : https://prove2.me/theorems/07037ac6-b9c8-5777-81a1-f776d438461c
-- title:
--   Conditional square-root time increment estimate for the moving weighted heat gradient history
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and frame speed, and write $b=c-2\eta$ and $\lambda=\eta^2-c\eta$. On real $L^2(\mathbb R)$ with Lebesgue measure, let $G_u$ for positive lag $u$ be the first spatial derivative of the heat operator with kernel $e^{\lambda u}g_u(x+bu-y)$, where $x,y\in\mathbb R$ are spatial variables and $g_u(w)=(4\pi u)^{-1/2}\exp(-w^2/(4u))$ is the Gaussian at displacement $w$. Set $G_u=0$ at nonpositive lags.
--
--   This conditional estimate assumes real times $a<R$ and $a\le s\le t\le R$ with $\delta=t-s>0$ and $a\le s-\delta$. Let $h=R-a$ be the time horizon and $K\ge0$ a real constant. Assume the $L^2(\mathbb R)$-valued forcing $F$ on real times satisfies $\|F(q)\|_2\le K$ for every $q\in[a,R]$. Assume that $q\mapsto G_{t-q}F(q)$ and $q\mapsto G_{s-q}F(q)$ are Bochner integrable over $[a,t]$ and $[a,s]$, respectively. Define the gradient coefficient $C_h=e^{|\lambda|h}/\sqrt{\pi}$ and the generator coefficient $J_h=e^{|\lambda|h}\bigl(5\sqrt{2}/2+|b|\sqrt h/\sqrt\pi+|\lambda|h\bigr)$. The coefficient for positive-lag time differences of the gradient is $T_h=2\sqrt{2}\,C_hJ_h$. With $\|\cdot\|_2$ denoting the $L^2$ norm,
--
--   $$
--   \left\|\int_a^t G_{t-q}F(q)\,dq-\int_a^s G_{s-q}F(q)\,dq\right\|_2\le (5C_hK+2T_hK)\sqrt{t-s}.
--   $$
--
--   The estimate controls the difference of the two spatially differentiated Duhamel histories by the square root of the time increment under the stated separation from the initial time.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHeatGradientDuhamelHolder.lean, lines 303-531, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_03.hex_37.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientDuhamelHolder
import Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
    {eta c a R s t K : ℝ}
    (haR : a < R) (hK : 0 ≤ K)
    (has : a ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s) (hfar : a ≤ s - (t - s))
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (s - q) (F q))
      volume a s) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Gradient eta c (s - q) (F q)‖ ≤
      (5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by sorry
