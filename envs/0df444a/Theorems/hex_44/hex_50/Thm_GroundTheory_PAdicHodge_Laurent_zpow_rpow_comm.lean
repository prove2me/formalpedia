-- Prove2me | Theorems.hex_44.hex_50.Thm_GroundTheory_PAdicHodge_Laurent_zpow_rpow_comm
-- name    : GroundTheory.PAdicHodge.Laurent.zpow_rpow_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:02.311532+00:00
-- url     : https://prove2.me/theorems/4450b6f7-df46-529e-b91d-e2259b8e0619
-- title:
--   Laurent: zpow rpow comm
-- statement:
--   The Laurent construction uses the zpow rpow comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L23-L25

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
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.zpow_rpow_comm {x : ℝ} (hx : 0 < x) (n : ℤ) (s : ℝ) : (x ^ s) ^ n = (x ^ n) ^ s := by sorry
