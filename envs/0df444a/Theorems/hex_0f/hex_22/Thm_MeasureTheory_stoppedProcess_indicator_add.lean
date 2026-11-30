-- Prove2me | Theorems.hex_0f.hex_22.Thm_MeasureTheory_stoppedProcess_indicator_add
-- name    : MeasureTheory.stoppedProcess_indicator_add
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:03.578787+00:00
-- url     : https://prove2.me/theorems/0f222ebe-29fc-52d3-98d4-9f2f0a2cb905
-- title:
--   Measure Theory: stopped Process indicator add
-- statement:
--   The source theorem `MeasureTheory.stoppedProcess_indicator_add` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L36-L41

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

theorem MeasureTheory.stoppedProcess_indicator_add [AddZeroClass E] {s : Set Ω} :
    stoppedProcess (fun i ↦ s.indicator ((X + Y) i)) τ
      = stoppedProcess (fun i ↦ s.indicator (X i)) τ
        + stoppedProcess (fun i ↦ s.indicator (Y i)) τ := by sorry
