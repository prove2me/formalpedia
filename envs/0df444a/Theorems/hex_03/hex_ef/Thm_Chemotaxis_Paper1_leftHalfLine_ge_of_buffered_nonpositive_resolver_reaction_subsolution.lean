-- Prove2me | Theorems.hex_03.hex_ef.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_buffered_nonpositive_resolver_reaction_subsolution
-- name    : Chemotaxis.Paper1.leftHalfLine_ge_of_buffered_nonpositive_resolver_reaction_subsolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:07.288223+00:00
-- url     : https://prove2.me/theorems/03ef4e6a-db91-5816-b5f3-2943ae2a3152
-- title:
--   Conditional left half-line comparison with a buffer for a nonpositive chemotactic coefficient
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$ be the chemotactic flux exponent, reaction exponent, elliptic source exponent, and chemotactic coefficient, respectively, with $m,\alpha,\gamma\ge 1$ and $\chi\le 0$. Let $T>0$ be the terminal time, $x_0\in\mathbb R$ the right endpoint of the comparison half-line, $R\ge 0$ the buffer width, $c\in\mathbb R$ the drift coefficient, $M\ge 0$ a common upper bound, and $H\ge 0$ the allowance in the scalar subsolution inequality. Assume $(-\chi)M^m(e^{-R}/2)M^\gamma\le H$.
--
--   Let $q$ be a jointly continuous real-valued function on $\mathbb R^2$ and $b$ a continuous real-valued function on $\mathbb R$. For every time $t\in[0,T]$ and every spatial point $x\in\mathbb R$, assume $q(t,x)\in[0,M]$, and for every $t\in[0,T]$ assume $b(t)\in[0,M]$. Assume $b(0)\le q(0,x)$ for every $x\le x_0$. For every $t\in[0,T]$ and every $x\in[x_0,x_0+R]$, assume $b(t)\le q(t,x)$.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume the ordinary partial derivatives $q_t$, $q_x$, and $q_{xx}$ exist, where $q_{xx}$ is the spatial derivative of $q_x$. Assume that the ordinary time derivative $b'(t)$ exists for every $t\in(0,T]$. For $t\in[0,T]$, write $V(t,x)=\frac12\int_{\mathbb R}e^{-|x-y|}q(t,y)\,dy$ with the source raised to the power $\gamma$, that is, $V(t,x)=\frac12\int_{\mathbb R}e^{-|x-y|}q(t,y)^\gamma\,dy$. Here $y$ is the spatial integration variable and $V_x$ denotes the spatial derivative of $V$. Write $g(s)=s(1-s^\alpha)$ for the reaction at scalar value $s$. For every $t\in(0,T]$ and every $x<x_0$, assume the following equation, with $q$, $V$, and their derivatives evaluated at $(t,x)$.
--   $$
--   q_t=q_{xx}+cq_x-\chi\bigl(mq^{m-1}q_xV_x+q^m(V-q^\gamma)\bigr)+g(q).
--   $$
--   Assume also that $b'(t)+H\le g(b(t))$ for every $t\in(0,T]$. Conditional on these hypotheses, the comparison is
--   $$
--   b(t)\le q(t,x)\qquad\text{for every }t\in[0,T]\text{ and every }x\le x_0.
--   $$
--
--   This result propagates a scalar lower bound on the closed left half-line. It uses the prescribed ordering on the adjacent buffer together with the explicit allowance for the contribution from beyond the buffer to the nonlocal elliptic term.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNegBufferedHalfLineComparisonNatural.lean, lines 24-476, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.leftHalfLine_ge_of_buffered_nonpositive_resolver_reaction_subsolution
    (p : CMParams) (hchi : p.χ ≤ 0)
    {T x₀ R c M H : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hR : 0 ≤ R) (hM : 0 ≤ M) (_hH : 0 ≤ H)
    (hdefect :
      (-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ) ≤ H)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, b 0 ≤ q 0 x)
    (hbuffer : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x ∈ Set.Icc x₀ (x₀ + R), b t ≤ q t x)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt b (deriv b t) t)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t + H ≤ reactionFun p.α (b t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, b t ≤ q t x := by sorry
