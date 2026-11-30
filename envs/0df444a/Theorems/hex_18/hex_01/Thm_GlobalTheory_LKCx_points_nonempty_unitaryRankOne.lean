-- Prove2me | Theorems.hex_18.hex_01.Thm_GlobalTheory_LKCx_points_nonempty_unitaryRankOne
-- name    : GlobalTheory.LKCx.points_nonempty_unitaryRankOne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:05:09.775447+00:00
-- url     : https://prove2.me/theorems/18015fdf-00ec-5892-96d0-548b2fcb279c
-- title:
--   LKCx: points nonempty unitary Rank One
-- statement:
--   The LKCx construction uses the points nonempty unitary Rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PointsNonemptyUnitaryRankOne.lean#L199-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PointsNonemptyUnitaryRankOne.lean#L199-L203

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example

theorem GlobalTheory.LKCx.points_nonempty_unitaryRankOne : ∃ v, sigPosH ((ex 1 one_ne_zero).gram_herm v) = 1 ∧
    ∀ x t hx Kf K', Nonempty (Pts (ex 1 one_ne_zero) v exPair.β x t hx Kf K') := by sorry
