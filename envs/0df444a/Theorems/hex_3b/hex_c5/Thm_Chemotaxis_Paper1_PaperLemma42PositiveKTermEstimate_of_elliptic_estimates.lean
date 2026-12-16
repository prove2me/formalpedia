-- Prove2me | Theorems.hex_3b.hex_c5.Thm_Chemotaxis_Paper1_PaperLemma42PositiveKTermEstimate_of_elliptic_estimates
-- name    : Chemotaxis.Paper1.PaperLemma42PositiveKTermEstimate_of_elliptic_estimates
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:31.472035+00:00
-- url     : https://prove2.me/theorems/3bc591aa-9682-590a-bc55-f16232da277d
-- title:
--   Conditional lower-barrier term estimate for small nonnegative sensitivity
-- statement:
--   Let $m\ge1$, $\alpha\ge1$, and $\gamma\ge1$ be the real diffusion, logistic, and elliptic source exponents, and require $\alpha=m+\gamma-1$. The real chemotactic sensitivity satisfies $0\le\chi<\min\{\tfrac12,\chi_\ast\}$, where $\chi_\ast$ is the prescribed sensitivity threshold for the system parameters. Let $M\ge1$ be the real profile cap and let the real decay rates satisfy $0<\kappa<1$ and $\kappa<\widetilde\kappa\le\min\{(1+\alpha)\kappa,m\kappa+\tfrac12,1\}$. Set the wave speed to $c=\kappa+\kappa^{-1}$. Let $K=K(M,\kappa,\widetilde\kappa,m,\gamma)$ be the prescribed lower-barrier estimate constant and $S(c,\widetilde\kappa)$ the prescribed speed factor in the amplitude threshold. Choose a real amplitude $D$ with $D\ge1$ and $D>(1+|\chi|K)/S(c,\widetilde\kappa)$. Write $b(x)=e^{-\kappa x}-De^{-\widetilde\kappa x}$ and $x_0=\log D/(\widetilde\kappa-\kappa)$ for the lower barrier and its zero.
--
--   For each continuous, uniformly bounded profile $u$ on $\mathbb R$ satisfying $0\le u(x)\le\min\{M,e^{-\kappa x}\}$ for every $x$, write $v$ for the frozen whole-line elliptic response to $u^\gamma$. The result is conditional on both $v(x)\le H_{M,\kappa,\gamma}(x)$ and $|v'(x)|\le H_{M,\kappa,\gamma}(x)$ holding for every such $u$ and every $x\ge0$, where $H_{M,\kappa,\gamma}$ is the prescribed right-tail elliptic bound. Then for every such $u$ and every $x>x_0$,
--   $$
--   m b(x)^{m-1}|v'(x)|\,|b'(x)|+b(x)b(x)^{m-1}v(x)\le Ke^{-\widetilde\kappa x}.
--   $$
--   Here primes denote spatial derivatives.
--
--   This estimate gives a common exponential bound for the sum of the absolute derivative coupling and the term involving the elliptic response itself on the open lower-barrier tail.
-- source:
--   Chemotaxis/Paper1/WaveLemma42Paper.lean, lines 2193-2397, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem Chemotaxis.Paper1.PaperLemma42PositiveKTermEstimate_of_elliptic_estimates
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (hV : PaperLemma42EllipticVEstimate p κ M)
    (hVx : PaperLemma42EllipticVxEstimate p κ M) :
    PaperLemma42PositiveKTermEstimate p c κ κtilde M D := by sorry
