-- Prove2me | Theorems.hex_11.hex_35.Thm_Peng1990_SMP_costLin_expansion
-- name    : Peng1990.SMP.costLin_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:45.781277+00:00
-- url     : https://prove2.me/theorems/1135332e-956c-4579-a9b1-3022f06b47d6
-- title:
--   Duality: the expanded cost equals the integrated Hamiltonian gap
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. We use the mission's control problem: state equation $dx=g(x,v)\,dt+\sum_j\sigma^j(x,v)\,dB^j$, $x(0)=x_0$, admissible controls $v$ (progressive, $U$-valued, all moments bounded), cost $J(v)=E\big[\int_0^Tl(x,v)\,dt+h(x(T))\big]$, under Assumption 3 of the paper. For an admissible $u$ with state $y$, $v_0\in U$, a progressive set $D$ and $\tau<T$, the spike perturbation is $u^\varepsilon=v_0$ on $D\cap\{\tau\le s\le\tau+\varepsilon\}$ and $u^\varepsilon=u$ elsewhere. Let $u$ have finite cost, let $x^\varepsilon,y_1^\varepsilon,y_2^\varepsilon$ be as in Lemma 1 (`variational_data`), and let $(p,K)$ and $(P,Q)$ solve the first and second adjoint equations (19)-(20), with $P$ symmetric. Let $\Lambda^\varepsilon$ denote the second-order expansion of the cost,
--   $$\Lambda^\varepsilon=E\int_0^T\Big(l(y,u^\varepsilon)-l(y,u)+l_x\cdot(y_1+y_2)+\tfrac12y_1^\top l_{xx}y_1\Big)dt+E\Big[h_x(y(T))\cdot(y_1+y_2)(T)+\tfrac12y_1(T)^\top h_{xx}(y(T))y_1(T)\Big].$$
--   Then, as $\varepsilon\downarrow0$,
--   $$\Lambda^\varepsilon=\int_\tau^{\tau+\varepsilon}E\big[\mathbf 1_D(s)\,\delta H(s)\big]ds+o(\varepsilon),$$
--   where $\delta H=H(y,v_0,p,K)-H(y,u,p,K)+\tfrac12\sum_j(\sigma^j(y,v_0)-\sigma^j(y,u))^\top P(\sigma^j(y,v_0)-\sigma^j(y,u))$ and $H(x,v,p,K)=l(x,v)+\langle p,g(x,v)\rangle+\sum_j\langle K^j,\sigma^j(x,v)\rangle$.
--
--   The proof applies Itô's product rule to $\langle p,y_1+y_2\rangle$ and $\mathrm{tr}(P\,y_1y_1^\top)$, which is the duality argument of the paper.
--
--   This is one step of the proof of the stochastic maximum principle (Peng 1990).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. duality between the variational equations (5)-(6) and the adjoint equations (19)-(20)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.costLin_expansion {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
  (hV : Peng1990.SMP.VarData cp (Peng1990.SMP.brownianFiltration hB) P B y u D τ v0 xε y1 y2) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K)
  (h2 : Peng1990.SMP.SolvesSecondAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K Pm Q)
  (hsym : ∀ t ≤ cp.T, ∀ (ω : Ω), (Pm t ω).IsSymm) :
    (fun ε => costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)
      - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by sorry
