-- Prove2me | Theorems.hex_1d.hex_e8.Thm_MFIrrev_Equilibrium_x_sq_riemann_upper
-- name    : MFIrrev.Equilibrium.x_sq_riemann_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:36:06.74842+00:00
-- url     : https://prove2.me/theorems/1de85027-40d4-5e86-a45d-41b8014353e5
-- title:
--   Upper Riemann bound for $E\int_0^T e^{-\rho t}(X^I_t)^2dt$
-- statement:
--   Work in the setting of Section 2 with $\delta\ge0$ and $\rho\ge0$. Let $I$ be a control (an $\mathbb F$-adapted, nonnegative, nondecreasing, right-continuous process) and let $X=X^I$ be the controlled capacity (2.4) started at $x$. Let $V\ge0$ be an $\mathcal F_0$-measurable random variable, let $T>0$ and $N\ge1$, and put $h=T/N$ and $t_k=kh$.
--
--   Then the left-endpoint Riemann sums of $e^{-\rho t}X_t^2$ are dominated by the time integral, up to a factor that tends to $1$ as $h\to0$:
--
--   $$E\Big[V\sum_{k=0}^{N-1}h\,e^{-\rho t_k}X_{t_k}^2\Big]\;\le\;e^{(2\delta+\rho)h}\,E\Big[V\int_0^T e^{-\rho t}X_t^2\,dt\Big].$$
--
--   In the verification theorem (Proposition 4.1), this controls the quadratic cost $c\,(X_t)^2$ and the error terms of the discrete-time expansion of $e^{-\rho t}w(X_t,\varepsilon_t)$ on a grid by the admissibility bound $E\int_0^\infty e^{-\rho t}X_t^2\,dt<\infty$ of (2.5). It holds for every control, without any sign or integrability assumption.
--
--   **Formalization Note** Expectations and the time integral are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands. The time integral is over $[0,T)$, and the grid points are real numbers converted with `Real.toNNReal`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: the quadratic-cost term E∫_0^T e^{-ρt}c(X^I_t)^2 dt in the Itô–Meyer expansion; capacity (2.4), controls p. 6, admissibility (2.5)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem x_sq_riemann_upper (m : Params) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω) (T : ℝ) (hT : 0 < T)
    (N : ℕ) (hN : 0 < N) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        X m S x I (T * k / N).toNNReal ω ^ 2) ∂P ≤
    ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * (T / N))) *
      ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)) ∂P := by sorry
end MFIrrev.Equilibrium
