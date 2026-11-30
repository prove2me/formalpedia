-- Prove2me | Theorems.hex_37.hex_1d.Thm_Peng1990_SMP_simple_eval_progressive
-- name    : Peng1990.SMP.simple_eval_progressive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:42.047379+00:00
-- url     : https://prove2.me/theorems/371d5fd7-3a8a-55b9-8a4d-9cc8550c71bb
-- title:
--   Simple integrands are progressive
-- statement:
--   Let $(\mathcal F^t)$ be a filtration. A simple integrand on $[0,T]$ is $H(s)=\sum_i\xi_i\mathbf 1_{(t_i,t_{i+1}]}(s)$ for a partition $0=t_0\le\dots\le t_r=T$ with $\xi_i\in L^2$ and $\mathcal F^{t_i}$-measurable; its elementary integral is $I_t(H)=\int_0^tH\,dB^j=\sum_i\xi_i\,(B^j(t_{i+1}\wedge t)-B^j(t_i\wedge t))$. Every simple integrand $H$ is a progressively measurable process.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.simple_eval_progressive {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {T : ℝ≥0} (H : Peng1990.SMP.SimpleIntegrand 𝓕 P T) :
    IsStronglyProgressive 𝓕 H.eval := by sorry
