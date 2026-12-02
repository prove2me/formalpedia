-- Prove2me | Theorems.hex_01.hex_47.Thm_RankBasedSDI_LoadBalancing_xhat_initial_jump
-- name    : RankBasedSDI.LoadBalancing.xhat_initial_jump
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:39:58.895382+00:00
-- url     : https://prove2.me/theorems/0147b62d-2cff-5ed0-abda-0c3d2255e750
-- title:
--   Initial jump: $|\hat X^n_i(0)-\hat X^n_i(0-)|\le n^{-1/2}$
-- statement:
--   **The jump of the scaled queue length at time zero is negligible.**
--
--   For the $n$-th system and every server $i \in [N]$, almost surely
--
--   $$
--   \big|\hat X^n_i(0) - \hat X^n_i(0-)\big| \le n^{-1/2},
--   $$
--
--   where $\hat X^n_i(0-) = n^{-1/2}X^n_i(0-)$ is the scaled initial queue length and $\hat X^n_i(0) = n^{-1/2}X^n_i(0)$.
--
--   By the balance equation (2.1), $X^n_i(0) = X^n_i(0-) + E^n_i(0) + A^n_i(0) - D^n_i(0)$ with $E^n_i(0) = A^n_i(0) = 0$. Moreover $D^n_i(0) = S^n_i(0) \in \{0,1\}$ almost surely, since the initial residual service time $Z^n_i(0) \ge 0$ and the first service time $Z^n_i(1)$ is a.s. strictly positive, the service-time law $\Phi^{\mathrm{ser}}_i$ having no atom at $0$.
--
--   Consequently $\hat X^n(0) - \hat X^n(0-) \to 0$, and under (IC0) the scaled initial states $\hat X^n(0)$ converge in law to $\mu_0$. This is how the limit process in Proposition 4.1(iii) acquires the initial law $\mu_0$.
--
--   **Formalization Note** For $n = 0$ Lean's convention $x/\sqrt 0 = 0$ makes both sides $0$.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §2.1: balance equation (2.1), service process (2.8), initial condition and (IC0) on p. 6; used for the initial law in Proposition 4.1(iii)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem xhat_initial_jump {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) :
    ∀ᵐ ω ∂S.P, ∀ i : Fin N, |Xhat S n ω 0 i - Xhat0 S n ω i| ≤ (Real.sqrt n)⁻¹ := by sorry

end RankBasedSDI.LoadBalancing
