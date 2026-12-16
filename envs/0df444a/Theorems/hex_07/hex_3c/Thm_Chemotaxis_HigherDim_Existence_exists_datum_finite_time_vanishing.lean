-- Prove2me | Theorems.hex_07.hex_3c.Thm_Chemotaxis_HigherDim_Existence_exists_datum_finite_time_vanishing
-- name    : Chemotaxis.HigherDim.Existence.exists_datum_finite_time_vanishing
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:44.786387+00:00
-- url     : https://prove2.me/theorems/073c6597-b1dc-5c25-a28d-339374a9bfa0
-- title:
--   Finite-time loss of a positive lower bound on smooth bounded domains
-- statement:
--   Let $n\ge 1$ be an integer. Let $\Omega=\{x\in\mathbb R^n:\varphi(x)<0\}$ be a nonempty bounded connected domain with $\varphi\in C^\infty(\mathbb R^n)$ and $\nabla\varphi\ne0$ wherever $\varphi=0$. Fix $\chi,\alpha,\gamma,\mu,\nu>0$, $0<m<1$ and $\beta,a,b\ge0$. Consider the density $u$ and signal $v$ with homogeneous Neumann conditions on $\partial\Omega$ and equations
--   $$
--   \begin{aligned}
--   u_t&=\Delta u-\chi\nabla\cdot\bigl(u^m(1+v)^{-\beta}\nabla v\bigr)+u(a-bu^\alpha),\\
--   0&=\Delta v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   A maximal branch is a classical solution with positive density, either global or with a finite lifetime at whose endpoint the density becomes arbitrarily large or arbitrarily small.
--
--   There exist $u_0\in C^2(\mathbb R^n)$, $\varepsilon,\tau>0$ and $M\in\mathbb R$ with $u_0\ge\varepsilon$ on $\mathbb R^n$ and $\nabla u_0\cdot\nabla\varphi=0$ on $\partial\Omega$ such that the following hold.
--
--   1. At least one maximal branch has initial density $u_0$ on $\overline\Omega$.
--   2. Every such branch has finite lifetime $0<T\le\tau$ and satisfies $u(t,x)\le M$ on $[0,T)\times\overline\Omega$. Moreover,
--   $$
--   \forall\delta>0\;\forall s\in[0,T)\;\exists t\in(s,T)\;\exists x\in\overline\Omega,\qquad u(t,x)<\delta.
--   $$
--
--   Thus the same initial density forces loss of a uniform positive lower bound on every branch while preserving a common upper bound. The points where the density is small may vary with time.
-- source:
--   Chemotaxis/HigherDim/Existence/FiniteTimeVanishing.lean, lines 59-84, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem Chemotaxis.HigherDim.Existence.exists_datum_finite_time_vanishing
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (P : Parameters) :
    ∃ (u₀ : Scalar n) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧
      NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      Nonempty (MaximalSolution Ω φ P u₀) ∧
      ∀ branch : MaximalSolution Ω φ P u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
          (hsol : IsSolution Ω φ P Tmax u₀ u v)
          (halt : EndpointAlternative Ω Tmax u),
          branch = .finite Tmax u v hT hsol halt ∧
            Tmax ≤ τ ∧
            (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
            ∀ δ > 0, ∀ s ∈ Ico 0 Tmax,
              ∃ t ∈ Ioo s Tmax, ∃ x ∈ closure Ω, u t x < δ := by sorry
