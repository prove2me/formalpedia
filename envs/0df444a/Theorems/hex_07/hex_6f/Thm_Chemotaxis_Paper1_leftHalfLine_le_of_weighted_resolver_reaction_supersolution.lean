-- Prove2me | Theorems.hex_07.hex_6f.Thm_Chemotaxis_Paper1_leftHalfLine_le_of_weighted_resolver_reaction_supersolution
-- name    : Chemotaxis.Paper1.leftHalfLine_le_of_weighted_resolver_reaction_supersolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:18.845397+00:00
-- url     : https://prove2.me/theorems/076fd8b5-e4ea-53c8-b538-beb38d6c2e38
-- title:
--   Conditional upper comparison on a left half-line for a coupled chemotaxis equation
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic sensitivity, logistic reaction and signal production, respectively, and let $\chi>0$ be the chemotactic coefficient. Let $T>0$ be the final time, $x_0\in\mathbb R$ the spatial endpoint and $c\in\mathbb R$ the drift coefficient. Let $0\le M\le G$ be density bounds and let $D_-\in\mathbb R$ be a proposed lower bound on the signal. Let $q\colon\mathbb R^2\to\mathbb R$ be a jointly continuous density and let $a\colon\mathbb R\to\mathbb R$ be a continuous scalar upper comparison profile. For every $t\in[0,T]$, assume $0\le q(t,x)\le G$ for all $x\in\mathbb R$, $0\le q(t,x)\le M$ for all $x\le x_0$, and $0\le a(t)\le M$. Assume $q(0,x)\le a(0)$ for every $x\le x_0$ and $q(t,x_0)\le a(t)$ for every $t\in[0,T]$.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume that the time derivative $q_t$ and the first and second spatial derivatives $q_x$ and $q_{xx}$ exist at $(t,x)$. Assume that the time derivative $a'(t)$ exists for every $t\in(0,T]$. For each $t\in[0,T]$, let $v(t,\cdot)$ be the bounded whole-line solution of $-v_{xx}+v=q(t,\cdot)^\gamma$. Write $v_x$ for its spatial derivative and $g(s)=s(1-s^\alpha)$ for the reaction at density $s\ge 0$. For every $t\in(0,T]$ and every $x<x_0$, assume
--   $$
--   q_t=q_{xx}+c q_x-\chi\bigl(mq^{m-1}q_xv_x+q^m(v-q^\gamma)\bigr)+g(q),
--   $$
--   with the terms evaluated at $(t,x)$.
--
--   The upper comparison is conditional on the additional bound $D_-\le v(t,x)$ for every $t\in(0,T]$ and every $x<x_0$. Assume also that the scalar profile satisfies
--   $$
--   g(a(t))+\chi a(t)^m\bigl(a(t)^\gamma-D_-\bigr)\le a'(t)\qquad\text{for every }t\in(0,T].
--   $$
--   Then
--   $$
--   q(t,x)\le a(t)\qquad\text{for every }t\in[0,T]\text{ and every }x\le x_0.
--   $$
--
--   The comparison propagates the initial and endpoint ordering to the entire left half-line using a scalar upper profile whose reaction inequality incorporates the lower bound on the elliptic signal.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineWeightedComparison.lean, lines 490-793, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.leftHalfLine_le_of_weighted_resolver_reaction_supersolution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ c M G Dlo : ℝ} {q : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hconta : Continuous a)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqleft : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (harange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      a t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, q 0 x ≤ a 0)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, q t x₀ ≤ a t)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt a (deriv a t) t)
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
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      Dlo ≤ frozenElliptic p (q t) x)
    (hpdea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      reactionFun p.α (a t) +
          p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Dlo) ≤
        deriv a t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, q t x ≤ a t := by sorry
