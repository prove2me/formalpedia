-- Prove2me | Theorems.hex_2d.hex_40.Thm_MFIrrev_Equilibrium_Xbar_markov
-- name    : MFIrrev.Equilibrium.Xbar_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:39:02.4925+00:00
-- url     : https://prove2.me/theorems/2d40837d-7d3a-52b7-9cf2-76dfb85bdfa5
-- title:
--   Markov property of $(\bar X,\varepsilon)$ at dyadic times
-- statement:
--   Work in the regime-switching setting of Section 2. For an initial capacity $x$ let $\bar X^x$ be the process (4.14), $\bar X^x_t=x\exp\big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_u}du+\int_0^t\sigma_{\varepsilon_u}dB_u\big)$, and for $j\in\{1,2\}$ let $P_j=P(\,\cdot\mid\varepsilon_0=j)$.
--
--   Fix a dyadic time $s=a/2^p$, an $\mathcal F_s$-measurable random element $Z$ with values in a measurable space $\Gamma$, and a measurable $\Phi:\Gamma\times\mathbb R^{[0,\infty)}\times\{1,2\}^{[0,\infty)}\to[0,\infty]$. Then
--
--   $$\mathbb E\Big[\Phi\big(Z,(\bar X^x_{s+r})_{r\ge0},(\varepsilon_{s+r})_{r\ge0}\big)\Big]=\sum_{j=1}^2\mathbb E\Big[\mathbf 1_{\{\varepsilon_s=j\}}\,\Psi_j\big(Z,\bar X^x_s\big)\Big],\qquad\Psi_j(z,y)=\mathbb E_{P_j}\Big[\Phi\big(z,(\bar X^y_r)_{r\ge0},(\varepsilon_r)_{r\ge0}\big)\Big].$$
--
--   In words, given $\mathcal F_s$, the future of $(\bar X^x,\varepsilon)$ is distributed as $(\bar X^y,\varepsilon)$ under $P_j$ with the current state $y=\bar X^x_s$ and regime $j=\varepsilon_s$. This is the Markov property of the controlled-capacity process at dyadic times. It is the basic tool behind the dynamic programming principle for the optimal stopping problem (4.13) in the proof of Proposition 4.2.
--
--   **Formalization Note** `Xbar m S y r` is $\bar X^y_r$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_markov (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) {γ : Type} [MeasurableSpace γ]
    (Z : Ω → γ) (hZ : Measurable[S.ℱ ((a : ℝ≥0) / 2 ^ p)] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by sorry
end MFIrrev.Equilibrium
