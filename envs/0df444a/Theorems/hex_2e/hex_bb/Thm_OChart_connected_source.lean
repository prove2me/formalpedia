-- Prove2me | Theorems.hex_2e.hex_bb.Thm_OChart_connected_source
-- name    : OChart.connected_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:04.300892+00:00
-- url     : https://prove2.me/theorems/2ebbbf92-d59a-5cfc-8895-6e3b4df59387
-- title:
--   OChart: connected source
-- statement:
--   The OChart construction uses the connected source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L65-L71
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L65-L71

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem OChart.connected_source (a : OChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by sorry
