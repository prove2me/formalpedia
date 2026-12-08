-- Prove2me | Theorems.hex_36.hex_35.Thm_MFIrrev_Equilibrium_ito_riemann_dyadic
-- name    : MFIrrev.Equilibrium.ito_riemann_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:15:59.046216+00:00
-- url     : https://prove2.me/theorems/3635d8b9-5a67-5d62-91e8-b7bd89eb9212
-- title:
--   The Itô integral $\int_0^s\sigma_{\varepsilon_u}dB_u$ is the limit of left-point Riemann sums
-- statement:
--   Work in the regime-switching setting of Section 2, where $M_t=\int_0^t\sigma_{\varepsilon_u}\,dB_u$ is the Itô integral appearing in the explicit solution (4.14) of $\bar X$ (with continuous paths and $M_0=0$).
--
--   Fix $t\ge0$ and $k,j\in\mathbb N$ with $j\le 2^k$, and put $s=jt/2^k$. For $n\in\mathbb N$ consider the uniform grid $u_i=i\,t/2^{n+k}$, $i\ge0$, whose first $2^nj$ cells exactly cover $[0,s]$. Then the left-point Riemann sums
--
--   $$R_n=\sum_{i=0}^{2^nj-1}\sigma_{\varepsilon_{u_i}}\big(B_{u_{i+1}}-B_{u_i}\big)$$
--
--   converge to $M_s$ in probability as $n\to\infty$.
--
--   Thus the Itô integral, which is defined through some predictable approximation, is in fact the limit of the canonical left-point Riemann sums of the paths of $(B,\varepsilon)$ on these grids. Because the grids for a fixed mesh unit $t$ are nested and shift-compatible, this identifies $M_{s+r}-M_s$ (for dyadic $s,r$) with the same path functional evaluated on the shifted pair $(B_{s+\cdot}-B_s,\varepsilon_{s+\cdot})$. This is the flow property of $\bar X$ needed, together with the Markov property of $(B,\varepsilon)$, for the dynamic programming principle behind Proposition 4.2.
--
--   **Formalization Note** Convergence in probability is `TendstoInMeasure P`; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) (X̄ in terms of ∫σ_{ε_s}dB_s) and Appendix A, proof of Proposition 4.2; standard identification of the Itô integral of a càdlàg integrand with left-point Riemann sums, cf. Protter, Stochastic Integration and Differential Equations, Ch. II, Theorem 21

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ito_riemann_dyadic (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (2 ^ n * j),
        m.σ (S.ε ((i : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω) *
          (S.B (((i : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ (n + k)) ω -
            S.B ((i : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω)) atTop
      (S.M ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k)) := by sorry
end MFIrrev.Equilibrium
