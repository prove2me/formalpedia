-- Prove2me | Theorems.hex_1a.hex_53.Thm_Peng1990_SMP_simple_dense
-- name    : Peng1990.SMP.simple_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:23.344467+00:00
-- url     : https://prove2.me/theorems/1a535f41-b387-501e-9f8f-4a7f04eed7cd
-- title:
--   Simple integrands are dense in $L^q_{\mathcal F}$
-- statement:
--   Let $(\mathcal F^t)$ be a filtration on a finite measure space and $T\ge0$. A simple integrand on $[0,T]$ is $H(s)=\sum_i\xi_i\mathbf 1_{(t_i,t_{i+1}]}(s)$ for a partition $0=t_0\le\dots\le t_r=T$ with $\xi_i\in L^2$ and $\mathcal F^{t_i}$-measurable; its elementary integral is $I_t(H)=\int_0^tH\,dB^j=\sum_i\xi_i\,(B^j(t_{i+1}\wedge t)-B^j(t_i\wedge t))$. For every progressively measurable $H$ with $E\int_0^T|H|^2ds<\infty$ there is one sequence of simple integrands $H_m$ on $[0,T]$ such that for every $q\ge1$ with $E\int_0^T|H|^q\,ds<\infty$ all coefficients of $H_m$ lie in $L^q$ and
--   $$E\int_0^T|H_m(s)-H(s)|^q\,ds\longrightarrow0 .$$
--   (The $H_m$ are lagged cell averages of $H$ over uniform partitions.)
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral (Ikeda-Watanabe, Ch. II, Lemma 1.1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.simple_dense {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ≥0} (H : ℝ≥0 → Ω → ℝ) (hH : Peng1990.SMP.L2F 𝓕 P T H) :
    ∃ Hs : ℕ → SimpleIntegrand 𝓕 P T, ∀ q : ℕ, 1 ≤ q → LmF 𝓕 P T q H →
      (∀ m i, MemLp ((Hs m).ξ i) q P) ∧
      Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ q ∂volume ∂P) atTop (𝓝 0) := by sorry
