-- Prove2me | Theorems.hex_41.hex_22.Thm_biSup_add_biSup
-- name    : biSup_add_biSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:47.881802+00:00
-- url     : https://prove2.me/theorems/4122bcaa-c445-58af-bb42-357cda9843f4
-- title:
--   bi Sup add bi Sup: bi Sup add bi Sup
-- statement:
--   The bi Sup add bi Sup construction uses the bi Sup add bi Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L3-L27
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L3-L27

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false

theorem biSup_add_biSup
    {ι κ : Sort*}
    {p : ι → Prop} {q : κ → Prop} (hp : ∃ i, p i) (hq : ∃ j, q j)
    {f : ι → ENNReal} {g : κ → ENNReal} :
    (⨆ i, ⨆ _ : p i, f i) + (⨆ j, ⨆ _ : q j, g j) =
    (⨆ i, ⨆ j, ⨆ _ : p i, ⨆ _ : q j, f i + g j) := by sorry
