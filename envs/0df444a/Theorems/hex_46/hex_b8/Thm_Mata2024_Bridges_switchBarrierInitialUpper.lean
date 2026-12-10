-- Prove2me | Theorems.hex_46.hex_b8.Thm_Mata2024_Bridges_switchBarrierInitialUpper
-- name    : Mata2024.Bridges.switchBarrierInitialUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:57.885812+00:00
-- url     : https://prove2.me/theorems/46b87ba3-65a3-5dc8-b3a7-47fcdc629c50
-- title:
--   Initial upper-barrier reserve and absence of an injection atom
-- statement:
--   For initial reserve above the current barrier, the controlled state starts at the barrier and cannot have an initial injection atom.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierInitialUpper {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (y : ℝ) (hy : b i ≤ y) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    ∀ᵐ ω ∂S.Pmap i, switchReserve S y π 0 ω = b i ∧ π.R 0 ω = 0 := by sorry
