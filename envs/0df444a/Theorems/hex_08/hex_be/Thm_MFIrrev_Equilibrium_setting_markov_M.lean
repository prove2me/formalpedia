-- Prove2me | Theorems.hex_08.hex_be.Thm_MFIrrev_Equilibrium_setting_markov_M
-- name    : MFIrrev.Equilibrium.setting_markov_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:31:09.213691+00:00
-- url     : https://prove2.me/theorems/08be3f8e-b7a5-5072-9a57-282376fdf447
-- title:
--   Markov property of $(\int\sigma_\varepsilon dB,\ \varepsilon)$ at dyadic times
-- statement:
--   Work in the regime-switching setting of Section 2, let $M_t=\int_0^t\sigma_{\varepsilon_u}\,dB_u$ be the Itô integral of (4.14), and for $j\in\{1,2\}$ let $P_j=P(\,\cdot\mid\varepsilon_0=j)$.
--
--   Fix a dyadic time $s=a/2^p$, an $\mathcal F_s$-measurable random element $Z$ with values in a measurable space $\Gamma$, and a measurable $\Phi:\Gamma\times\mathbb R^{[0,\infty)}\times\{1,2\}^{[0,\infty)}\to[0,\infty]$. Then
--
--   $$\mathbb E\Big[\Phi\big(Z,\ (M_{s+r}-M_s)_{r\ge0},\ (\varepsilon_{s+r})_{r\ge0}\big)\Big]=\sum_{j=1}^{2}\mathbb E\Big[\mathbf 1_{\{\varepsilon_s=j\}}\,\psi_j(Z)\Big],\qquad\psi_j(z)=\mathbb E_{P_j}\Big[\Phi\big(z,\ (M_r)_{r\ge0},\ (\varepsilon_r)_{r\ge0}\big)\Big].$$
--
--   This is the Markov property of the pair $(M,\varepsilon)$ at dyadic times: given $\mathcal F_s$, the future increments of the stochastic integral and the future of the regime chain behave like a fresh copy of $(M,\varepsilon)$ started in regime $\varepsilon_s$. Since $\bar X_t=x\exp(-\delta t+\frac12\int_0^t\sigma^2_{\varepsilon_u}du+M_t)$, it yields the Markov property of $(\bar X,\varepsilon)$ needed for the dynamic programming principle of the stopping problem (4.13).
--
--   **Formalization Note** The right-hand side is $\sum_j\int_{\{\varepsilon_s=j\}}\psi_j(Z)\,dP$ with $\psi_j$ a lower Lebesgue integral against `Pcond P S j`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem setting_markov_M (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) {γ : Type} [MeasurableSpace γ]
    (Z : Ω → γ) (hZ : Measurable[S.ℱ ((a : ℝ≥0) / 2 ^ p)] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (fun r => S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => S.M r ω') (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by sorry
end MFIrrev.Equilibrium
