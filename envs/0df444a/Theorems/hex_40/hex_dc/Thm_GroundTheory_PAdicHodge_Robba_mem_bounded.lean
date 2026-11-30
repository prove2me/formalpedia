-- Prove2me | Theorems.hex_40.hex_dc.Thm_GroundTheory_PAdicHodge_Robba_mem_bounded
-- name    : GroundTheory.PAdicHodge.Robba.mem_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:11.102137+00:00
-- url     : https://prove2.me/theorems/40dcb8e5-d5f7-4c34-a194-efd104a945c5
-- title:
--   Robba: mem bounded
-- statement:
--   The Robba construction uses the mem bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L322-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L322-L323

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.mem_bounded {f : Robba K} :
    f ∈ bounded K ↔ BddAbove (Set.range fun n => ‖f.coeff n‖) := by sorry
