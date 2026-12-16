-- Prove2me | Theorems.hex_44.hex_46.Thm_Chemotaxis_Paper1_paperStepSource_locallyUniform_nonDiagonal
-- name    : Chemotaxis.Paper1.paperStepSource_locallyUniform_nonDiagonal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:15:57.577935+00:00
-- url     : https://prove2.me/theorems/44460f2d-dcd6-577a-872e-c8e33a4e7278
-- title:
--   Conditional locally uniform convergence of the implicit Euler Green source for distinct input profiles
-- statement:
--   Let $m\ge1$ be the chemotactic flux exponent, $\alpha\ge1$ the reaction exponent, $\gamma\ge1$ the signal production exponent, and $\chi\in\mathbb R$ the chemotactic sensitivity. Let $M>0$ be the upper height and let $\kappa,c,\lambda\in\mathbb R$ be the exponential barrier parameter, wave speed, and scalar multiplying the previous profile, respectively. For real-valued profiles $v,Y,F$ on $\mathbb R$, write $G(v,Y,F)=\mathcal N(v,F)+\lambda Y$ for the Green source, where $\mathcal N$ is the chemotaxis step nonlinearity evaluated at frozen input $v$ and candidate profile $F$, and $Y$ is the previous profile. The speed $c$ does not enter this source expression.
--
--   Let $u_n,Z_n,W_n$ be sequences of real-valued profiles on $\mathbb R$ indexed by $n\in\mathbb N$, and let $u,Z,W$ be their respective limits. For every $n$, require each of $u_n$ and $u$ to be continuous, uniformly bounded, and nonincreasing, with values between $0$ and $\min\{M,e^{-\kappa x}\}$ at every $x\in\mathbb R$. Require $0\le W_n(x)\le M$ for every $n$ and $x$, and $0\le W(x)\le M$ for every $x$. Assume $u_n\to u$, $Z_n\to Z$, $W_n\to W$, and $W_n'\to W'$ uniformly on every compact interval, where primes denote first spatial derivatives. Also assume that for every $R>0$ there is a real $B\ge0$ such that $|W'(x)|\le B$ for all $x\in[-R,R]$.
--
--   Under these conditions the Green sources converge locally uniformly. More precisely, for every radius $R>0$ and tolerance $\varepsilon>0$, there is a natural number $N$ such that
--   $$
--   \bigl|G(u_n,Z_n,W_n)(x)-G(u,Z,W)(x)\bigr|<\varepsilon
--   \qquad\text{for all }n\ge N\text{ and all }x\in[-R,R].
--   $$
--
--   This result justifies passage to the limit in the Green source on compact intervals when the frozen input, previous profile, and candidate update vary separately. It does not require those three profiles to coincide.
-- source:
--   Chemotaxis/Paper1/WavePaperAdaptiveSourceCompactness.lean, lines 11-164, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_d4.Def_Chemotaxis_Paper1_WavePaperTermConvergence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set
open Chemotaxis

theorem Chemotaxis.Paper1.paperStepSource_locallyUniform_nonDiagonal
    (p : CMParams) {c lam M κ : ℝ}
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (hM : 0 < M)
    (husTrap : ∀ n, InMonotoneWaveTrapSet κ M (us n))
    (huTrap : InMonotoneWaveTrapSet κ M u)
    (hWs0 : ∀ n x, 0 ≤ Ws n x) (hWsM : ∀ n x, Ws n x ≤ M)
    (hW0 : ∀ x, 0 ≤ W x) (hWM : ∀ x, W x ≤ M)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W)
    (hWds : LocallyUniformConverges
      (fun n x => deriv (Ws n) x) (fun x => deriv W x))
    (hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x)) :
    LocallyUniformConverges
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n))
      (paperStepSource p c lam u Z W) := by sorry
