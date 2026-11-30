-- Prove2me | Theorems.hex_46.hex_ca.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_weight_shift
-- name    : GroundTheory.PAdicHodge.Laurent.tendsto_weight_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:15.706815+00:00
-- url     : https://prove2.me/theorems/46ca11e9-500a-4e49-8a21-ebfa0e9503c5
-- title:
--   Laurent: tendsto weight shift
-- statement:
--   The Laurent construction uses the tendsto weight shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L278-L282

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.tendsto_weight_shift (hh : ConvergesAt h τ) :
    Tendsto (fun k : ℕ => ‖h (H + k)‖ * τ ^ (H + (k : ℤ))) cofinite (𝓝 0) := by sorry
