-- Prove2me | Theorems.hex_05.hex_2b.Thm_ici_cap_iio_empty
-- name    : ici_cap_iio_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:24.622797+00:00
-- url     : https://prove2.me/theorems/052bc13e-8e80-528c-9695-bd09b2ce97af
-- title:
--   ici cap iio empty: ici cap iio empty
-- statement:
--   The ici cap iio empty construction uses the ici cap iio empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L6-L9
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L6-L9

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem ici_cap_iio_empty (y : Real) : (Ici y ∩ Iio y) = ∅ := by sorry
