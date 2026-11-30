-- Prove2me | Theorems.hex_0c.hex_9f.Thm_GroundTheory_PAdicHodge_Robba_isUnit_of_mem_bounded
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_of_mem_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:21.51892+00:00
-- url     : https://prove2.me/theorems/0c9f1b3e-8314-528b-845e-7d1ec674703d
-- title:
--   Robba: is Unit of mem bounded
-- statement:
--   The Robba construction uses the is Unit of mem bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L176-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L176-L290

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable [IsDiscreteValuationRing (normInteger K)]

theorem GroundTheory.PAdicHodge.Robba.isUnit_of_mem_bounded {f : Robba K} (hf : f ∈ bounded K) (h0 : f ≠ 0) : IsUnit f := by sorry
