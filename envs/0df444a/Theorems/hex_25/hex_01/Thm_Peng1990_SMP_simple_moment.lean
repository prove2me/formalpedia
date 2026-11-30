-- Prove2me | Theorems.hex_25.hex_01.Thm_Peng1990_SMP_simple_moment
-- name    : Peng1990.SMP.simple_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:23.349159+00:00
-- url     : https://prove2.me/theorems/25015f15-c89a-5942-9f68-818242ed477b
-- title:
--   Fixed-time moment inequality for elementary stochastic integrals
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. A simple integrand on $[0,T]$ is $H(s)=\sum_i\xi_i\mathbf 1_{(t_i,t_{i+1}]}(s)$ for a partition $0=t_0\le\dots\le t_r=T$ with $\xi_i\in L^2$ and $\mathcal F^{t_i}$-measurable; its elementary integral is $I_t(H)=\int_0^tH\,dB^j=\sum_i\xi_i\,(B^j(t_{i+1}\wedge t)-B^j(t_i\wedge t))$. Let $k\ge1$, let $H$ be a simple integrand on $[0,T]$ whose coefficients lie in $L^{2k}$, and $t\le T$. Then
--   $$\Big(E\Big|\int_0^tH\,dB^j\Big|^{2k}\Big)^{1/k}\le (2k^2+2)\int_0^t\big(E|H(s)|^{2k}\big)^{1/k}ds .$$
--   This Burkholder-type bound in Minkowski form is what gives the $\varepsilon$-scaling of moments of the variational processes in Lemma 1.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. used for estimate (7)-(10) in the proof of Lemma 1

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.simple_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {T : ℝ≥0}
  (H : Peng1990.SMP.SimpleIntegrand (Peng1990.SMP.brownianFiltration hB) P T) (j : Fin d) (k : ℕ) (hk : 1 ≤ k)
  (hξ : ∀ (i : Fin H.r), MemLp (H.ξ i) (↑(2 * k)) P) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, |H.integral (fun s ω => B s ω j) t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      momC k * ∫ s in Set.Icc (0 : ℝ) t,
        (∫ ω, |H.eval s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by sorry
