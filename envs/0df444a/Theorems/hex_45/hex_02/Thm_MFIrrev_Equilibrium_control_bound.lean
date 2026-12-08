-- Prove2me | Theorems.hex_45.hex_02.Thm_MFIrrev_Equilibrium_control_bound
-- name    : MFIrrev.Equilibrium.control_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:18:14.092498+00:00
-- url     : https://prove2.me/theorems/45022fff-233e-5686-92d5-8bf11551876e
-- title:
--   Discrete investment cost $\le E\int_{(0,T]}e^{-\rho t}Y_t\,d(e^{I})_t$
-- statement:
--   Work in the setting of Section 2 with $\rho+\delta\ge0$, and let $I$ be a control: an $\mathbb F$-adapted, nonnegative, nondecreasing, right-continuous process with $I_{0-}=0$. Let $Y_t=x\exp\big(-(\delta t+\frac12\int_0^t\sigma^2_{\varepsilon_u}du)+\int_0^t\sigma_{\varepsilon_u}dB_u\big)$ be the uncontrolled capacity with $x\ge0$, and let $\mu_I$ be the Stieltjes measure of the nondecreasing path $t\mapsto e^{I_t}$, so that $\mu_I((a,b])=e^{I_b}-e^{I_a}$ for $0\le a\le b$.
--
--   Fix $T\ge0$ and $N\ge1$, and let $t_k=kT/N$. Then for every $\mathcal F_0$-measurable $V$ with $0\le V\le1$,
--
--   $$E\Big[V\sum_{k=0}^{N-1}e^{-\rho t_{k+1}}\,Y_{t_{k+1}}\big(e^{I_{t_{k+1}}}-e^{I_{t_k}}\big)\Big]\;\le\;E\Big[V\int_{(0,T]}e^{-\rho t}\,Y_t\;\mu_I(dt)\Big],$$
--
--   where both sides may be $+\infty$.
--
--   The left-hand side is the cost of investment over $(0,T]$ computed on the time grid, with the capacity evaluated at the right endpoint of each grid cell. This is the form in which the investment cost appears when Itô's formula for $e^{-\rho t}w(X^I_t,\varepsilon_t)$ is applied step by step, using $w'\le\kappa$ on each jump of the control. The right-hand side is the investment cost $\int_{(0,T]}e^{-\rho t}X^I_t\circ dI_t=\int_{(0,T]}e^{-\rho t}Y_t\,d(e^{I})_t$ of (2.3), restricted to $(0,T]$. The inequality lets the discrete verification argument be compared with the continuous-time cost functional, for every grid and without any integrability assumption.
--
--   **Formalization Note** Expectations are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands. The grid points are the $\mathbb R_{\ge0}$-valued `T * k / N`, and $\mu_I$ is `expMeasure I ω`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 2, eqs. (2.3)–(2.4) (investment cost ∫e^{-ρt}X^I_t∘dI_t and the explicit form X^I = Y e^{I}); Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27, control term κ∫e^{-ρt}X^I_t dI^c_t and jump terms in the Itô–Meyer formula

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem control_bound (m : Params) (hρδ : 0 ≤ m.ρ + m.δ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 ≤ x) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I) (T : ℝ≥0) (N : ℕ) (hN : 0 < N)
    (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P ≤
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P := by sorry
end MFIrrev.Equilibrium
