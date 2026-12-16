-- Prove2me | Theorems.hex_37.hex_a1.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:19.48993+00:00
-- url     : https://prove2.me/theorems/37a10a70-38d2-5229-86ed-0ec0079193d3
-- title:
--   Conditional drift-heat restart for a traveling-wave perturbation
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary conditions. Let $m,\alpha,\gamma\ge1$ be real exponents for the density factor in the chemotactic flux, the logistic reaction, and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Let $M\ge0$ be a real strip height and let $T\ge0$ be a real time horizon. Choose real restart and terminal times $a,b$ with $0<a<b<T$. Let $u_0$ be a bounded uniformly continuous initial density on $\mathbb R$. Assume that the supremum norm Lipschitz coefficient of the truncated mild map, $|\chi|(2/\sqrt{4\pi})L_F(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used at strip height $M$. Let $U$ be the fixed point of this map, continuous in time on $[0,T]$ with values in the bounded uniformly continuous functions. Assume that the real parameters $\theta$ and $\zeta$ satisfy $0<\theta<1$, $0<\zeta<1$, and $\zeta(1+\theta)<\theta$. Assume also that for every $s\in[0,T]$ and every $y\in\mathbb R$ one has $0\le U(s,y)\le M$.
--
--   Let $c>0$ be a real wave speed and let $P,Q$ be the real-valued density and signal wave profiles on $\mathbb R$. Assume that for every $y\in\mathbb R$ they satisfy $P(y)>0$, $P''(y)+cP'(y)-\chi(P^mQ')'(y)+P(y)(1-P(y)^\alpha)=0$, and $Q''(y)-Q(y)+P(y)^\gamma=0$, with primes denoting spatial derivatives. Assume $(P,Q)\to(1,1)$ as $y\to-\infty$ and $(P,Q)\to(0,0)$ as $y\to+\infty$. Define the density ceiling $B$ to be $1$ if $\chi\le0$ and $(1/(1-\chi))^{1/\alpha}$ otherwise. With $\kappa(c)$ denoting the wave tail exponent associated with speed $c$, assume $0<P(y)\le\min\{B,\exp(-\kappa(c)y)\}$ for every $y\in\mathbb R$. Assume that $P$ is continuous and differentiable everywhere, $P'$ is continuous and differentiable everywhere, and $P'(y)\to0$ at both spatial infinities. Assume that $Q$ and $Q'$ are differentiable everywhere and that for every $y\in\mathbb R$ one has $Q(y)\ge0$, $|Q(y)|\le B^\gamma$, and $|Q'(y)|\le B^\gamma$. Finally, let the real constants $D,E\ge0$ satisfy $|P'(y)|\le D$ and $|P''(y)|\le E$ for every $y\in\mathbb R$, and assume that $P''$ is continuous.
--
--   Write $\widetilde U$ for the extension of $U$ obtained by holding the endpoint profiles constant outside $[0,T]$. At time $s$ and moving-frame position $y$, set $W_s(y)=\widetilde U(s,y+cs)$ and $Z_s(y)=W_s(y)-P(y)$. Let $\Phi_s$ denote the physical chemotactic flux of $U$ in the original spatial coordinate at time $s$, before multiplication by $-\chi$, and set $r(v)=v(1-v^\alpha)$ for a nonnegative density value $v$. Define the unweighted forcing profile by $J_s(y)=-\chi\bigl(\Phi_s'(y+cs)-(P^mQ')'(y)\bigr)+r(W_s(y))-r(P(y))$. For a lag $\tau\ge0$, let $S_c(\tau)$ be the undamped whole-line heat evolution with drift $c$, obtained by evolving a spatial profile under ordinary heat flow for time $\tau$ and evaluating it at the position shifted by $c\tau$. Under these conditions, for every moving-frame position $x\in\mathbb R$,
--
--   $$
--   Z_b(x)=\bigl(S_c(b-a)Z_a\bigr)(x)+\int_a^b\bigl(S_c(b-s)J_s\bigr)(x)\,ds.
--   $$
--
--   The identity represents the density perturbation at time $b$ as the undamped drift-heat evolution of the perturbation at time $a$ plus the accumulated difference between the trajectory and wave flux derivatives and reactions over $[a,b]$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorRestartWindowNatural.lean, lines 55-434, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped Interval
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
    (p : CMParams) {M T a b theta zeta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let Ext := wholeLineBUCTrajectoryExtend hT Traj
    (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
        (fun y => (Ext a).1 (y + c * a) - Uw y) x +
      ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
        (canonicalGeneratorForcingRaw p c hM hT
          Traj Uw Vw s) x := by sorry
