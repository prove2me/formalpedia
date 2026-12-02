-- Prove2me | Theorems.hex_46.hex_de.Thm_MFIrrev_Equilibrium_PiCDF_nondecreasing_solution
-- name    : MFIrrev.Equilibrium.PiCDF_nondecreasing_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:07.146456+00:00
-- url     : https://prove2.me/theorems/46debe8c-8991-5dee-a2c8-74609595f47d
-- title:
--   For $b_1\le b_2$, $\Pi$ of (4.32) is a nondecreasing solution of (4.26)
-- statement:
--   Let $\delta>0$, $\sigma_1,\sigma_2>0$, $0<p_1,p_2<1$, let $b_1\le b_2$, let $\theta_1<\theta_2<0$ be roots of $\bar\phi$ (4.29), and let $(A_1,A_2,B_1,B_2)$ solve (4.31). Then the function $\Pi$ of (4.32) is a nondecreasing solution of the stationary problem (4.26):
--
--   1. $\Pi(\cdot,j)$ is nondecreasing for $j=1,2$, and $\Pi(z,j)=0$ for $z<b_j$;
--   2. $\Pi(\cdot,j)$ is continuous, $C^1$ on $\mathbb R\setminus\{b_j\}$ and $C^2$ on $\mathbb R\setminus\{b_1,b_2\}$;
--   3. for $z>b_j$ with $z\notin\{b_1,b_2\}$,
--   $$\tfrac12\sigma_j^2\Pi''(z,j)+\big(\delta+\tfrac12\sigma_j^2\big)\Pi'(z,j)+\sum_{k}P_{kj}\Pi(z,k)=0;$$
--   4. $\Pi(z,j)\to\pi_j$ as $z\to\infty$.
--
--   This combines the construction of Section 4.2 with the monotonicity check in the proof of Proposition 4.6, under the paper's ordering (4.20) $a_1\le a_2$. The case $b_1=b_2$ is included; then (4.32) has no middle piece.
--
--   **Formalization Note** The coupling term is $\sum_kP_{kj}\Pi(z,k)$, the forward equation; the display (4.26) prints the transposed indices, see the mission discussion. Regime index `0` is the paper's regime 1; the barriers are written `![b1, b2] j`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.2, (4.20) and (4.26)–(4.32), pp. 20–22, and the proof of Proposition 4.6 in Appendix A (pp. 28–29)

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem PiCDF_nondecreasing_solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 ≤ b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ j, Monotone fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    (∀ j, ∀ z, z < ![b1, b2] j → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    (∀ j, ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) {![b1, b2] j}ᶜ) ∧
    (∀ j, ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) {b1, b2}ᶜ) ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b1 → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) := by sorry
end MFIrrev.Equilibrium
