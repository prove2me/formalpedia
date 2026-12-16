-- Prove2me | Theorems.hex_0d.hex_82.Thm_Chemotaxis_Paper1_wholeLine_nonpos_of_linear_abs_pde
-- name    : Chemotaxis.Paper1.wholeLine_nonpos_of_linear_abs_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:38.788954+00:00
-- url     : https://prove2.me/theorems/0d82d7aa-9ace-5830-b907-b2576a89f28f
-- title:
--   Conditional preservation of nonpositivity under absolute-value parabolic bounds
-- statement:
--   Let $T>0$ be the time horizon, $A\ge 0$ a uniform upper bound, and $K,L\ge 0$ the coefficients of the absolute spatial derivative and the absolute function value, respectively. Let $d(t,x)$ be a jointly continuous real-valued function on $\mathbb R^2$, with $t$ denoting time and $x$ position. Assume $d(t,x)\le A$ for every $t\in[0,T]$ and every $x\in\mathbb R$, and $d(0,x)\le 0$ for every $x\in\mathbb R$. There are no spatial boundary conditions.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume the ordinary time derivative $d_t$ and the first and second spatial derivatives $d_x$ and $d_{xx}$ exist and satisfy
--   $$
--   d_t\le d_{xx}+K|d_x|+L|d|,
--   $$
--   where $|\cdot|$ denotes absolute value. The conditional conclusion is
--   $$
--   d(t,x)\le 0\qquad \text{for every }t\in[0,T]\text{ and every }x\in\mathbb R.
--   $$
--
--   The result is a whole-line maximum principle that propagates initial nonpositivity under a one-sided uniform bound and a differential inequality controlling the drift and zeroth-order terms by their magnitudes.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosWholeLineComparisonNatural.lean, lines 24-157, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set Real

theorem Chemotaxis.Paper1.wholeLine_nonpos_of_linear_abs_pde
    {T A K L : ℝ} {d : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcont : Continuous (fun z : ℝ × ℝ => d z.1 z.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, d t x ≤ A)
    (hinit : ∀ x, d 0 x ≤ 0)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => d s x)
        (deriv (fun s : ℝ => d s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => d t y)
        (deriv (fun y : ℝ => d t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => d s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x +
          K * |deriv (fun y : ℝ => d t y) x| + L * |d t x|) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, d t x ≤ 0 := by sorry
