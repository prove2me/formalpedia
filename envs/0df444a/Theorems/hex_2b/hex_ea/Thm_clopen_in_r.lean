-- Prove2me | Theorems.hex_2b.hex_ea.Thm_clopen_in_r
-- name    : clopen_in_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:00.646586+00:00
-- url     : https://prove2.me/theorems/2bea484d-1eef-4558-ba33-efefe751e4aa
-- title:
--   clopen in r: clopen in r
-- statement:
--   The clopen in r construction uses the clopen in r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L9-L13
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L9-L13

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem clopen_in_r (s : Set NNReal) : (s ≠ ∅ ∧ s ≠ Set.univ) → ¬ IsClopen s := by sorry
