-- Prove2me | Theorems.hex_12.hex_f7.Thm_MFIrrev_Equilibrium_theorem_4_1_fixed_point
-- name    : MFIrrev.Equilibrium.theorem_4_1_fixed_point
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T04:57:35.739277+00:00
-- url     : https://prove2.me/theorems/12f7d107-2e51-5937-ae6f-bd001b1d4061
-- title:
--   Theorem 4.1, existence part — the fixed-point problem (4.37) has a solution $Q^\star$
-- statement:
--   Assume the standing conditions of §2 ($\delta,\sigma_i,\rho,c,\kappa,\varphi_i,\zeta_i>0$, $p_i\in(0,1)$, $0<\alpha<1$, $\min_i\varphi_i>\rho+\delta$), Assumption 2.1 ($\rho>2\max\{\sigma_1^2,\sigma_2^2\}$), the root condition $1+\theta_2<0$ (stated as: $\bar\phi$ has no root in $[-1,0)$) and the pinned condition $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$. Fix an initial state $(x,i)$ with $x>0$.
--
--   For $Q\in(0,\infty)^2$ let $v^Q$ be the value of the optimal stopping problem (4.13) and let $(\mathcal RQ)_j=\pi_j^{-1}\int_0^\infty x\,p^Q_\infty(dx,j)$, where $p^Q_\infty$ is the stationary distribution of the capacity controlled by the barrier control (4.11) at the thresholds $a(Q)$ of $v^Q$. Then the fixed-point problem (4.37) has a solution: there are $Q^\star\in(0,\infty)^2$ and barriers $a\in(0,\infty)^2$ such that
--
--   1. $a$ is the pair of thresholds of the stopping problem at $Q^\star$: for every $y>0$ and $j\in\{1,2\}$,
--   $$v^{Q^\star}(y,j)<\kappa\iff y>a_j;$$
--   2. the process $(X^{I^\star}_t,\varepsilon_t)$ controlled by the barrier control $I^\star$ of (4.11) at $a$ admits a stationary distribution $p_\infty$ (the weak limit of its time-$t$ laws under $\mathbb P_{(x,i)}$), with finite regime-wise first moments, and
--   $$Q^\star_j=\frac1{\pi_j}\int_0^\infty x\,p_\infty(dx,j),\qquad j=1,2.$$
--
--   This is the existence half of Theorem 4.1 (Steps 1–4 of its proof, via Brouwer's fixed point theorem); combined with Proposition 4.3 it shows that $(I^\star,Q^\star)$ is a stationary mean-field equilibrium.
--
--   **Formalization Note.** Regimes are `Fin 2` (index `0` is regime 1). The stationary distribution is the limit law `HasLimitLaw` of the model definition, a probability measure on $\mathbb R\times\{1,2\}$; the first moment of regime $j$ is $\int z_1\mathbb 1\{z_2=j\}\,\mu(dz)$, required integrable.
-- source:
--   Aïd, Basei & Ferrari, A Stationary Mean-Field Equilibrium Model of Irreversible Investment in a Two-Regime Economy, arXiv:2305.00541v1, p. 23, Theorem 4.1 and its proof "1. Existence" (Steps 1–4), pp. 23–24; thresholds as in Proposition 4.2, p. 15

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium

theorem theorem_4_1_fixed_point (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) ∧ ∃ a : Fin 2 → ℝ, (∀ j, 0 < a j) ∧
      (∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) ∧
      ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
        Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
        Q j = (piStat m j)⁻¹ * ∫ z, (if z.2 = j then z.1 else 0) ∂μ := by sorry

end MFIrrev.Equilibrium
