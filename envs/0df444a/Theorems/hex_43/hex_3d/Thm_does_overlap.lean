-- Prove2me | Theorems.hex_43.hex_3d.Thm_does_overlap
-- name    : does_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:12.290751+00:00
-- url     : https://prove2.me/theorems/433d1ecb-3adc-477e-8bd3-09359db916db
-- title:
--   does overlap: does overlap
-- statement:
--   The does overlap construction uses the does overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L38-L44
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L38-L44

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem does_overlap (U : Set α) (V : Set α) (h : (U ∩ V).Nonempty) (hu : ¬ U ⊆ V) (hv : ¬ V ⊆ U)
  : Overlap U V := by sorry
