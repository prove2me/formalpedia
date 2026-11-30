-- Prove2me | Theorems.hex_3d.hex_85.Thm_GroundTheory_PAdicHodge_Robba_isUnit_one_add
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:12:07.925338+00:00
-- url     : https://prove2.me/theorems/3d8582d5-c524-4fa1-b14c-00acaf90630c
-- title:
--   Robba: is Unit one add
-- statement:
--   The Robba construction uses the is Unit one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L131-L138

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

theorem GroundTheory.PAdicHodge.Robba.isUnit_one_add {U : Robba K} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hU : ∀ ρ, s ≤ ρ → ρ < 1 → ConvergesAt U.coeff ρ ∧ gaussNorm U.coeff ρ < 1) :
    IsUnit (1 + U) := by sorry
