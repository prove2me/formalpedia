-- Prove2me | Theorems.hex_13.hex_8e.Thm_MeasureTheory_stoppedValue_add
-- name    : MeasureTheory.stoppedValue.add
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:06.224178+00:00
-- url     : https://prove2.me/theorems/138e9ea1-8e65-46c0-ab18-7d2e393b8884
-- title:
--   Measure Theory stopped Value: add
-- statement:
--   The source theorem `MeasureTheory.stoppedValue.add` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L126-L127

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

section stoppedProcess

variable [LinearOrder ι]

section Topology

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]

end Topology

end stoppedProcess

@[simp] theorem _root_.MeasureTheory.stoppedValue.add [Add E] {u v : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (u + v) τ = stoppedValue u τ + stoppedValue v τ := by sorry
