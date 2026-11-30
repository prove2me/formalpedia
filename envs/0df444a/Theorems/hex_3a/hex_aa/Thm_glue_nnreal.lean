-- Prove2me | Theorems.hex_3a.hex_aa.Thm_glue_nnreal
-- name    : glue_nnreal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:49.054328+00:00
-- url     : https://prove2.me/theorems/3aaaaa6d-8e57-4565-96f2-bf1d1b965bb7
-- title:
--   glue nnreal: glue nnreal
-- statement:
--   **NNReal gluing.** Given charts `a` (target `Ioo 0 1`, overlap image the lower
--   end-segment `Ioo 0 r`) and `b` (target inside `Iio 1`, overlap image the upper
--   end-segment `Ioo q 1` with `q` interior), there is a chart on `a.source ∪ b.source`
--   whose target is `(b.target ∩ Iic μ) ∪ Ioo μ (μ/ρ)` for some split values
--   `q < μ < 1`, `0 < ρ < 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueNNReal.lean#L24-L203
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueNNReal.lean#L24-L203

import Mathlib
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_24.hex_dd.Def_OneMfld_Normalize
import Definitions.hex_64.hex_0d.Def_OneMfld_GlueNNReal
set_option autoImplicit true
open Set

theorem glue_nnreal {M : Type*} [TopologicalSpace M] [T2Space M]
    (a b : OpenPartialHomeomorph M NNReal)
    (hat : a.target = Ioo 0 1)
    (hbt : b.target ⊆ Iio 1)
    {r q : NNReal}
    (ha : a '' (a.source ∩ b.source) = Ioo 0 r) (hr0 : 0 < r) (hr1 : r < 1)
    (hb : b '' (a.source ∩ b.source) = Ioo q 1)
    (hq : q ∈ b.target) :
    ∃ f : OpenPartialHomeomorph M NNReal, f.source = a.source ∪ b.source ∧
      ∃ μ ρ : NNReal, q < μ ∧ μ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
        f.target = (b.target ∩ Iic μ) ∪ Ioo μ (μ/ρ) := by sorry
