-- Prove2me | Theorems.hex_37.hex_ff.Thm_EthierKurtz_K2aux_stopped_adapted
-- name    : EthierKurtz.K2aux.stopped_adapted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:44:55.84661+00:00
-- url     : https://prove2.me/theorems/37ff1aba-a45f-53bc-a844-e052ab29b39d
-- title:
--   Stopped right-continuous adapted processes are adapted
-- statement:
--   Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space and let $\beta$ be a pseudo-metrizable Borel space. Let $N=(N_t)_{t\ge0}$ be an $(\mathcal F_t)$-adapted process with values in $\beta$ whose paths $u\mapsto N_u(\omega)$ are right-continuous. If $\tau$ is an $(\mathcal F_t)$-stopping time with values in $[0,\infty]$, then for every $t\ge0$ the stopped variable
--
--   $$
--   N^{\tau}_t = N_{t\wedge\tau}
--   $$
--
--   is $\mathcal F_t$-measurable.
--
--   So the stopped process of a right-continuous adapted process is again adapted. This is used to show that functionals of the stopped process $X^{\tau}$ at times $q\le s$ are $\mathcal F_s$-measurable.
--
--   **Formalization Note** The filtration need not be right-continuous. `stoppedProcess N τ t` is Mathlib's stopped process.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem stopped_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {β : Type*} [TopologicalSpace β]
    [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] {N : ℝ≥0 → Ω → β}
    (hN : ∀ t, Measurable[ℱ t] (N t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable[ℱ t] (stoppedProcess N τ t) := by sorry
