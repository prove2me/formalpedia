-- Prove2me | Theorems.hex_3c.hex_90.Thm_Peng1990_SMP_spike_expansion
-- name    : Peng1990.SMP.spike_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:23.812242+00:00
-- url     : https://prove2.me/theorems/3c9090f1-83f2-59c2-a530-35a5e657e25f
-- title:
--   Variational inequality: expansion of the cost along spike variations
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. We use the mission's control problem: state equation $dx=g(x,v)\,dt+\sum_j\sigma^j(x,v)\,dB^j$, $x(0)=x_0$, controls $v$ progressive with values in $U$ and all moments bounded, cost $J(v)=E\big[\int_0^Tl(x,v)\,dt+h(x(T))\big]$, under Assumption 3 of the paper ($g,\sigma,l,h$ twice continuously differentiable in $x$ with bounded derivatives, growth bounds in $(x,v)$). Let $u$ be admissible with state $y$ and finite cost, $v_0\in U$, $D$ progressive, $\tau<T$, and let $(p,K)$ and $(P,Q)$ solve the first and second adjoint equations with $P$ symmetric. Then there are states $x^\varepsilon$ of the spike perturbations $u^\varepsilon$ (all admissible with finite cost) such that
--   $$J(u^\varepsilon)-J(u)=\int_\tau^{\tau+\varepsilon}E\Big[\mathbf 1_D(s)\,\delta H(s)\Big]ds+o(\varepsilon),$$
--   where $\delta H=H(y,v_0,p,K)-H(y,u,p,K)+\tfrac12\sum_j(\sigma^j(y,v_0)-\sigma^j(y,u))^\top P(\sigma^j(y,v_0)-\sigma^j(y,u))$, with $H(x,v,p,K)=l(x,v)+\langle p,g(x,v)\rangle+\sum_j\langle K^j,\sigma^j(x,v)\rangle$ and $H_{xx}$ its Hessian in $x$.
--
--   This is one step of the proof of the stochastic maximum principle (Peng 1990).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. variational inequality for spike variations (main theorem proof)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.spike_expansion {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K)
  (h2 : Peng1990.SMP.SolvesSecondAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K Pm Q)
  (hsym : ∀ t ≤ cp.T, ∀ (ω : Ω), (Pm t ω).IsSymm) :
    ∃ xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ ε > 0, IsAdmissible cp (brownianFiltration hB) P (perturb u D τ ε v0) ∧
        SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) (xε ε) ∧
        CostIntegrable cp P (xε ε) (perturb u D τ ε v0)) ∧
      (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by sorry
