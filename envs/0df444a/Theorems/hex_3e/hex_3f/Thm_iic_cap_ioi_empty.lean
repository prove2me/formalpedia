-- Prove2me | Theorems.hex_3e.hex_3f.Thm_iic_cap_ioi_empty
-- name    : iic_cap_ioi_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:22.401363+00:00
-- url     : https://prove2.me/theorems/3e3f6a54-70ab-598f-b45f-f511ebe8bddc
-- title:
--   iic cap ioi empty: iic cap ioi empty
-- statement:
--   The iic cap ioi empty construction uses the iic cap ioi empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L11-L14
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L11-L14

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem iic_cap_ioi_empty (y : Real) : (Iic y ∩ Ioi y) = ∅ := by sorry
