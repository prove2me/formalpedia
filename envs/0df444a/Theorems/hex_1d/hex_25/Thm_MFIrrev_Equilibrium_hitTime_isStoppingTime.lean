-- Prove2me | Theorems.hex_1d.hex_25.Thm_MFIrrev_Equilibrium_hitTime_isStoppingTime
-- name    : MFIrrev.Equilibrium.hitTime_isStoppingTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:37:54.214761+00:00
-- url     : https://prove2.me/theorems/1d25d8a6-0393-54d6-9732-2748771582d2
-- title:
--   The hitting time $\tau^\star$ of the stopping region is a stopping time
-- statement:
--   Work in the regime-switching setting of Section 2: $B$ is a Brownian motion, $\varepsilon$ a two-state Markov chain with right-continuous, piecewise constant paths, and $\mathbb F$ the filtration they generate (augmented by null sets). Let $\bar X$ be the process (4.14) started at $x\in\mathbb R$,
--
--   $$\bar X_t=x\exp\Big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_s}\,ds+\int_0^t\sigma_{\varepsilon_s}\,dB_s\Big),$$
--
--   and let $a=(a_1,a_2)\in\mathbb R^2$ be arbitrary thresholds. Then the first entrance time into the stopping region
--
--   $$\tau^\star=\inf\{t\ge0:\ \bar X_t\le a_{\varepsilon_t}\}\qquad(\inf\emptyset=\infty)$$
--
--   is an $\mathbb F$-stopping time with values in $[0,\infty]$.
--
--   This is the measurability half of Proposition 4.2-(iii): it makes $\tau^\star$ an admissible stopping rule for the optimal stopping problem (4.13).
--
--   **Formalization Note** `hitTime m S a x` is $\tau^\star$ as a `WithTop ℝ≥0`-valued random time; regime index `0` is the paper's regime 1. No sign conditions on the parameters are needed.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2-(iii) (p. 16), definition of $\tau^\star$; measurability of first entrance times of right-continuous processes

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem hitTime_isStoppingTime (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a : Fin 2 → ℝ) (x : ℝ) :
    IsStoppingTime S.ℱ (hitTime m S a x) := by sorry
end MFIrrev.Equilibrium
