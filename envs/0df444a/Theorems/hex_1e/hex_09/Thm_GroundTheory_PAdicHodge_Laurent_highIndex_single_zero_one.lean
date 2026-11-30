-- Prove2me | Theorems.hex_1e.hex_09.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_single_zero_one
-- name    : GroundTheory.PAdicHodge.Laurent.highIndex_single_zero_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:56:15.081826+00:00
-- url     : https://prove2.me/theorems/1e099a86-7b28-4b7f-9b44-ad288f0180d4
-- title:
--   Laurent: high Index single zero one
-- statement:
--   The Laurent construction uses the high Index single zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L289-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L289-L291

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
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.highIndex_single_zero_one {ρ : ℝ} (hρ : 0 < ρ) :
    highIndex (Pi.single 0 (1 : K)) ρ = 0 := by sorry
