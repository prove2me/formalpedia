-- Prove2me | Theorems.hex_15.hex_1e.Thm_Peng1990_SMP_linear_sde_moment
-- name    : Peng1990.SMP.linear_sde_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:00.721052+00:00
-- url     : https://prove2.me/theorems/151e3eee-22ab-55af-bcad-b2eff2f7e48a
-- title:
--   $L^{2k}$ estimate for linear SDEs
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ its natural (uncompleted) filtration. Call a random field $b:[0,\infty)\times\Omega\times\mathbb R^\iota\to\mathbb R^\iota$ a Lipschitz coefficient with constant $L$ on $[0,T]$ if (1) $(s,\omega)\mapsto b(s,\omega,x)$ is progressive for each $x$, (2) $|b(s,\omega,x)-b(s,\omega,x')|\le L|x-x'|$ for all $s,\omega,x,x'$, and (3) $b(\cdot,\cdot,0)$ is progressive with $E\int_0^T|b(s,0)|^m\,ds<\infty$ for every $m$. A solution of the SDE $dx=b(s,x)\,ds+\sum_jc^j(s,x)\,dB^j$, $x(0)=\xi$, is a progressive process with $\sup_{t\le T}E|x(t)|^2<\infty$ satisfying the integral equation a.s. for each $t\le T$, with Itô integrals in the mission's sense. Let $A(s,\omega)$ and $C^j(s,\omega)$ be progressive $\iota\times\iota$ matrices with entries bounded by $L$, and $k\ge1$. There is a constant $K$ such that for all progressive $a,c^j$ having all moments ($E\int_0^T|\cdot|^m<\infty$ for all $m$) and every solution $x$ of the linear SDE
--   $$dx=(Ax+a)\,ds+\sum_j(C^jx+c^j)\,dB^j,\qquad x(0)=0,$$
--   and every $t\le T$,
--   $$\big(E|x(t)|^{2k}\big)^{1/k}\le K\Big[\Big(\int_0^T\big(E|a(s)|^{2k}\big)^{1/(2k)}ds\Big)^2+\sum_j\int_0^T\big(E|c^j(s)|^{2k}\big)^{1/k}ds\Big].$$
--   This is the estimate behind the orders $E|y_1|^{2k}=O(\varepsilon^k)$ and $E|y_2|^{2k}=O(\varepsilon^{2k})$ in Lemma 1 of the paper.
--
--   This is the SDE layer used for the state equation, the variational equations and their moment estimates (Lemma 1 of the paper).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Lemma 1 (moment estimates for the variational equations)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.linear_sde_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
  (hB : Peng1990.SMP.IsStdBrownian P B) {L : ℝ} (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
  (hA : ∀ (i i' : ι), IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => A s ω i i')
  (hC :
    ∀ (j : Fin d) (i i' : ι),
      IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => C j s ω i i')
  (hAb : ∀ (s : ℝ≥0) (ω : Ω) (i i' : ι), |A s ω i i'| ≤ L)
  (hCb : ∀ (j : Fin d) (s : ℝ≥0) (ω : Ω) (i i' : ι), |C j s ω i i'| ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, ∀ (a : ℝ≥0 → Ω → ι → ℝ) (c : Fin d → ℝ≥0 → Ω → ι → ℝ) (x : ℝ≥0 → Ω → ι → ℝ),
      AllLmF (brownianFiltration hB) P T a → (∀ j, AllLmF (brownianFiltration hB) P T (c j)) →
      SolvesSDE (brownianFiltration hB) P T B 0 (fun s ω z => A s ω *ᵥ z + a s ω)
        (fun j s ω z => C j s ω *ᵥ z + c j s ω) x →
      ∀ t ≤ T, (∫ ω, ‖x t ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
        K * ((∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖a s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (2 * k : ℝ))) ^ 2
          + ∑ j, ∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖c j s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ))) := by sorry
