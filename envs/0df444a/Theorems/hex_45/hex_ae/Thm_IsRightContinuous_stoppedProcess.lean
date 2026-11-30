-- Prove2me | Theorems.hex_45.hex_ae.Thm_IsRightContinuous_stoppedProcess
-- name    : IsRightContinuous.stoppedProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:26:06.652513+00:00
-- url     : https://prove2.me/theorems/45ae5d97-a687-40c9-8109-e8256ac73d84
-- title:
--   Is Right Continuous: stopped Process
-- statement:
--   If a trajectory of a process is right-continuous,
--   then the corresponding trajectory of the stopped process is also right-continuous.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L91-L102

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping



open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}



variable [LinearOrder ι]



variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]

theorem IsRightContinuous.stoppedProcess (hX : IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsRightContinuous (stoppedProcess X τ · ω) := by sorry
