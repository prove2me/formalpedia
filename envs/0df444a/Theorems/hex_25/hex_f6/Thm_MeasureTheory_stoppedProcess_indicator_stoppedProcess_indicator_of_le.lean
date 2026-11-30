-- Prove2me | Theorems.hex_25.hex_f6.Thm_MeasureTheory_stoppedProcess_indicator_stoppedProcess_indicator_of_le
-- name    : MeasureTheory.stoppedProcess_indicator_stoppedProcess_indicator_of_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:03.784651+00:00
-- url     : https://prove2.me/theorems/25f6d827-0d5b-5c37-bc3f-946d46065b87
-- title:
--   Measure Theory: stopped Process indicator stopped Process indicator of le
-- statement:
--   The source theorem `MeasureTheory.stoppedProcess_indicator_stoppedProcess_indicator_of_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L50-L62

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

theorem MeasureTheory.stoppedProcess_indicator_stoppedProcess_indicator_of_le [OrderBot ι] [Zero E]
    {σ : Ω → WithTop ι} (h : σ ≤ τ) :
    stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator
        (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ i)) σ
      = stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (X i)) σ := by sorry
