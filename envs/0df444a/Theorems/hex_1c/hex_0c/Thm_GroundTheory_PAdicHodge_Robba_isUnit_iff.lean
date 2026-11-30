-- Prove2me | Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:55.429791+00:00
-- url     : https://prove2.me/theorems/1c0ca1fd-3e41-4414-9820-f3235a91f7f6
-- title:
--   Robba: is Unit iff
-- statement:
--   The Robba construction uses the is Unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L382-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L382-L390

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

theorem GroundTheory.PAdicHodge.Robba.isUnit_iff {f : Robba K} :
    IsUnit f ↔ ∃ g : (bounded K)ˣ, ((g : bounded K) : Robba K) = f := by sorry
