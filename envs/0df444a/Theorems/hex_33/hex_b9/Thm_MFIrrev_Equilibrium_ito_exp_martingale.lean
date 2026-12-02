-- Prove2me | Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
-- name    : MFIrrev.Equilibrium.ito_exp_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:51:15.227991+00:00
-- url     : https://prove2.me/theorems/33b9a9fb-7d43-51d1-988c-823cf2ebcc67
-- title:
--   The stochastic exponential $\exp(qM-\tfrac{q^2}{2}\langle M\rangle)$ is a martingale
-- statement:
--   Work in the setting of Section 2: a Brownian motion $B$ and an independent two-state Markov chain $\varepsilon$ on a complete probability space $(\Omega,\mathcal F,P)$, with the augmented filtration $\mathbb F$ they generate. Let
--
--   $$M_t=\int_0^t\sigma_{\varepsilon_s}\,dB_s,\qquad \langle M\rangle_t=\int_0^t\sigma^2_{\varepsilon_s}\,ds$$
--
--   be the stochastic integral of (2.4) (in its continuous version with $M_0=0$) and its quadratic variation. Then for every $q\in\mathbb R$ the stochastic exponential
--
--   $$\mathcal E^{(q)}_t=\exp\Big(q\,M_t-\frac{q^2}{2}\,\langle M\rangle_t\Big),\qquad t\ge0,$$
--
--   is an $\mathbb F$-martingale under $P$. In particular $E[\mathcal E^{(q)}_t]=1$ for all $t$.
--
--   Since $\langle M\rangle_t\le\max_i\sigma_i^2\,t$ is bounded on bounded time intervals, Novikov's condition holds, so the local martingale $\mathcal E^{(q)}$ is a true martingale. The case $q=2$ is the density process $e^{2\int_0^T\sigma_{\varepsilon_u}dB_u-2\int_0^T\sigma^2_{\varepsilon_u}du}$ of the measure $\hat P$ in the proof of Proposition 4.1 (Appendix A), and general $q$ gives Dynkin's formula for the power functions $y^q$ of the capacity process (4.14), which is what the stopping problem (4.13) needs.
--
--   **Formalization Note** `sigSqInt m S t ω` is $\langle M\rangle_t(\omega)$ and `S.M` is the Itô integral, characterized in `IsSetting` through the platform relation `EthierKurtz.HasBrownianItoIntegral`. `Martingale` is Mathlib's notion: adapted, and $E[\mathcal E_t\mid\mathcal F_s]=\mathcal E_s$ a.s. for $s\le t$, which includes integrability.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching: Appendix A, proof of Proposition 4.1 (density dP̂/dP = exp(2∫σ_ε dB − 2∫σ_ε² du) and Girsanov's theorem); Novikov's criterion, e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Corollary 3.5.13, or Revuz–Yor, Proposition VIII.1.15

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ito_exp_martingale (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (q : ℝ) :
    Martingale (fun t ω => Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)) S.ℱ P := by sorry
end MFIrrev.Equilibrium
