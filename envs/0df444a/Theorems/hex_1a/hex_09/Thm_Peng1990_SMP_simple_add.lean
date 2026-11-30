-- Prove2me | Theorems.hex_1a.hex_09.Thm_Peng1990_SMP_simple_add
-- name    : Peng1990.SMP.simple_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:22.882814+00:00
-- url     : https://prove2.me/theorems/1a09a98d-1d1b-5a69-b30b-28eaff1f75c9
-- title:
--   Linear combinations of simple integrands are simple
-- statement:
--   Let $(\mathcal F^t)$ be any filtration and $T\ge0$. A simple integrand on $[0,T]$ is $H(s)=\sum_i\xi_i\mathbf 1_{(t_i,t_{i+1}]}(s)$ for a partition $0=t_0\le\dots\le t_r=T$ with $\xi_i\in L^2$ and $\mathcal F^{t_i}$-measurable; its elementary integral is $I_t(H)=\int_0^tH\,dB^j=\sum_i\xi_i\,(B^j(t_{i+1}\wedge t)-B^j(t_i\wedge t))$. For simple integrands $H,H'$ on $[0,T]$ and $c\in\mathbb R$ there is a simple integrand $G$ (on the common refinement of the two partitions) with $G(s,\omega)=H(s,\omega)+cH'(s,\omega)$ for all $s,\omega$ and, for every process $W$, every $t$ and $\omega$,
--   $$\textstyle\int_0^t G\,dW=\int_0^t H\,dW+c\int_0^t H'\,dW .$$
--   Moreover, if all coefficients of $H$ and $H'$ lie in $L^q$, so do those of $G$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral (Ikeda-Watanabe, Ch. II)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.simple_add {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  (H H' : Peng1990.SMP.SimpleIntegrand 𝓕 P T) (c : ℝ) :
    ∃ G : SimpleIntegrand 𝓕 P T, (∀ s ω, G.eval s ω = H.eval s ω + c * H'.eval s ω) ∧
      (∀ (W : ℝ≥0 → Ω → ℝ) t ω, G.integral W t ω = H.integral W t ω + c * H'.integral W t ω) ∧
      ∀ q : ℝ≥0∞, (∀ i, MemLp (H.ξ i) q P) → (∀ i, MemLp (H'.ξ i) q P) →
        ∀ i, MemLp (G.ξ i) q P := by sorry
