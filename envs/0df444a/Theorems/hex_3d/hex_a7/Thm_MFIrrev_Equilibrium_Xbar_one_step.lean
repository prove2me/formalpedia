-- Prove2me | Theorems.hex_3d.hex_a7.Thm_MFIrrev_Equilibrium_Xbar_one_step
-- name    : MFIrrev.Equilibrium.Xbar_one_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:36:11.415567+00:00
-- url     : https://prove2.me/theorems/3da7c087-92e0-5def-b126-00925c7298f1
-- title:
--   One-step dynamic programming identity for the stopping problem (4.13) on the dyadic grid
-- statement:
--   Work in the regime-switching setting of Section 2 with $\rho>0$, $\delta>0$. For an initial capacity $x\ge0$ let $\bar X^x$ be the process (4.14), let $P_j=P(\,\cdot\mid\varepsilon_0=j)$, and for a fixed aggregate vector $Q$ write
--
--   $$\ell(x,t,\omega)=e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t(\omega)}-2c\,\bar X^x_t(\omega)\big)$$
--
--   for the discounted running cost of the stopping problem (4.13).
--
--   Fix a dyadic time $s=a/2^p$, a step $h\ge0$, an event $A\in\mathcal F_s$, and a measurable function $g:\mathbb R\times\{1,2\}\to\mathbb R$ of linear growth, $|g(y,j)|\le K(1+y)$ for $y\ge0$. Then
--
--   $$\int_A\Big(\int_s^{s+h}\ell(x,t)\,dt+e^{-(\rho+\delta)(s+h)}\,g\big(\bar X^x_{s+h},\varepsilon_{s+h}\big)\Big)dP=\int_A e^{-(\rho+\delta)s}\,\mathbb E_{P_{\varepsilon_s}}\Big[\int_0^{h}\ell(y,t)\,dt+e^{-(\rho+\delta)h}\,g\big(\bar X^{y}_{h},\varepsilon_{h}\big)\Big]_{y=\bar X^x_s}dP.$$
--
--   In words: conditionally on $\mathcal F_s$, the discounted cost accumulated over $[s,s+h]$ plus the discounted terminal reward $g$ at $s+h$ equals $e^{-(\rho+\delta)s}$ times the same one-step functional started afresh from the current state $(\bar X^x_s,\varepsilon_s)$. This is the one-step dynamic programming identity on the dyadic grid; iterating it gives the discrete-time value iteration for the stopping problem (4.13), from which the optimal stopping time is obtained as a hitting time of a free boundary.
--
--   **Formalization Note** `Pcond P S j` is $P_j$ and regime index `0` is the paper's regime 1; the inner expectation is a Bochner integral taken under $P_{\varepsilon_s(\omega)}$ and evaluated at $y=\bar X^x_s(\omega)$. All time integrals are interval integrals in Lean.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_one_step (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (a p : ℕ) (h : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A) (g : ℝ → Fin 2 → ℝ)
    (hg : Measurable fun q : ℝ × Fin 2 => g q.1 q.2) (K : ℝ)
    (hgb : ∀ y j, 0 ≤ y → |g y j| ≤ K * (1 + y)) :
    ∫ ω in A, ((∫ t in (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)..(((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ),
          runCost m S Q x t ω)
        + Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p + h : ℝ≥0) : ℝ)) *
          g (Xbar m S x ((a : ℝ≥0) / 2 ^ p + h) ω) (S.ε ((a : ℝ≥0) / 2 ^ p + h) ω)) ∂P =
      ∫ ω in A, Real.exp (-(m.ρ + m.δ) * (((a : ℝ≥0) / 2 ^ p : ℝ≥0) : ℝ)) *
        ∫ ω', ((∫ t in (0 : ℝ)..(h : ℝ), runCost m S Q (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) t ω')
          + Real.exp (-(m.ρ + m.δ) * (h : ℝ)) *
            g (Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) h ω') (S.ε h ω'))
          ∂(Pcond P S (S.ε ((a : ℝ≥0) / 2 ^ p) ω)) ∂P := by sorry
end MFIrrev.Equilibrium
