-- Prove2me | Theorems.hex_08.hex_6c.Thm_frontier_UIIic
-- name    : frontier_UIIic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:35.528044+00:00
-- url     : https://prove2.me/theorems/086c5558-28d9-540c-97b7-b7e1c774bc8d
-- title:
--   frontier UIIic: frontier UIIic
-- statement:
--   The frontier of the closed lower piece `{y ≤ c}` of the unit interval is the single
--   level `{y = c}`, provided `0 < c < 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L144-L179
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L144-L179

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
set_option autoImplicit true
open Set Topology
noncomputable section

theorem frontier_UIIic {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    frontier {y : UnitInterval | (y : ℝ) ≤ c} = {y : UnitInterval | (y : ℝ) = c} := by sorry
