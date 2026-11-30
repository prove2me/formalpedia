-- Prove2me | Theorems.hex_3a.hex_25.Thm_GroundTheory_PAdicHodge_Robba_isUnit_single
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:28.057964+00:00
-- url     : https://prove2.me/theorems/3a25d3e3-61eb-4a73-a3c7-ac5dc306c622
-- title:
--   Robba: is Unit single
-- statement:
--   The Robba construction uses the is Unit single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L433-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L433-L436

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

theorem GroundTheory.PAdicHodge.Robba.isUnit_single (k : ℤ) {c : K} (hc : c ≠ 0) : IsUnit (single k c) := by sorry
