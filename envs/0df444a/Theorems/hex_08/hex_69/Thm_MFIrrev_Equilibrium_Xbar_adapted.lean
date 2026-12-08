-- Prove2me | Theorems.hex_08.hex_69.Thm_MFIrrev_Equilibrium_Xbar_adapted
-- name    : MFIrrev.Equilibrium.Xbar_adapted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:09:20.630212+00:00
-- url     : https://prove2.me/theorems/086923cd-1596-5c9d-98e9-68b1dd806a14
-- title:
--   The process $\bar X$ of (4.14) is adapted
-- statement:
--   In the regime-switching setting of Section 2, for every initial capacity $x\in\mathbb R$ and every time $t\ge0$ the random variable
--
--   $$\bar X^x_t=x\exp\Big(-\delta t+\tfrac12\int_0^t\sigma_{\varepsilon_s}^2\,ds+\int_0^t\sigma_{\varepsilon_s}\,dB_s\Big)$$
--
--   of (4.14) is $\mathcal F_t$-measurable, that is, the process $\bar X^x$ is adapted to the filtration $\mathbb F$.
--
--   Adaptedness is needed whenever stopping times are built from the path of $\bar X$, for instance the first grid time at which a discrete value iterate reaches the stopping reward $\kappa$.
--
--   **Formalization Note** The stochastic integral is the process `S.M` of the setting, characterised as an Itô integral by convergence in probability of step sums.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), standing assumptions of Section 2 (p. 5) and Assumption 2.1; definition (4.14) of the process

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_adapted (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) (x : ℝ) (t : ℝ≥0) : Measurable[S.ℱ t] (Xbar m S x t) := by sorry
end MFIrrev.Equilibrium
