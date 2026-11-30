-- Prove2me | Theorems.hex_21.hex_fb.Thm_reflect_image_Ioo_upper
-- name    : reflect_image_Ioo_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:49.199807+00:00
-- url     : https://prove2.me/theorems/21fb7944-cc4f-58f2-817f-f1a42360c3cf
-- title:
--   reflect image Ioo upper: reflect image Ioo upper
-- statement:
--   Reflection `y ↦ 1 - y` sends the upper end-segment `Ioo p 1 ⊆ ℝ≥0` to the lower
--   end-segment `Ioo 0 (1-p)`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L183-L192
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L183-L192

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
set_option autoImplicit true
open Set Topology
noncomputable section

theorem reflect_image_Ioo_upper {p : NNReal} (_hp : p < 1) :
    (fun y : NNReal => 1 - y) '' Ioo p 1 = Ioo 0 (1 - p) := by sorry
