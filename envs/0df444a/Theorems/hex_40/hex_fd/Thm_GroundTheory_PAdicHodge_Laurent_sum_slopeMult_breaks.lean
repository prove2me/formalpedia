-- Prove2me | Theorems.hex_40.hex_fd.Thm_GroundTheory_PAdicHodge_Laurent_sum_slopeMult_breaks
-- name    : GroundTheory.PAdicHodge.Laurent.sum_slopeMult_breaks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:21:21.679729+00:00
-- url     : https://prove2.me/theorems/40fd882b-4501-4094-9ffe-1817a2ba727c
-- title:
--   Laurent: sum slope Mult breaks
-- statement:
--   The Laurent construction uses the sum slope Mult breaks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L200-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L200-L241

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {α β : ℝ}
variable (hα : 0 < α) (hαβ : α ≤ β) (hA : ConvergesAt a α) (hB : ConvergesAt a β) (ha : a ≠ 0)
include hα hαβ hA hB ha

theorem GroundTheory.PAdicHodge.Laurent.sum_slopeMult_breaks :
    ∑ ρ ∈ (breaks_finite hα hαβ hA hB ha).toFinset, slopeMult a ρ =
      highIndex a β - lowIndex a α := by sorry
