-- Prove2me | Theorems.hex_2a.hex_78.Thm_two_components_other_chart
-- name    : two_components_other_chart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:54.931931+00:00
-- url     : https://prove2.me/theorems/2a784c12-e298-4e11-8b38-e88b7b21f7d2
-- title:
--   two components other chart: two components other chart
-- statement:
--   The other chart also sees the two components as end-segments, one lower and one
--   upper (in one of the two possible arrangements).
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L357-L438
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L357-L438

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem two_components_other_chart [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    (hbt : b.target = Ioo 0 1)
    (haconn : IsConnected a.source)
    (hab : (a.source \ b.source).Nonempty)
    {W₀ W₁ : Set M}
    (hW₀ : ∀ z ∈ W₀, connectedComponentIn (a.source ∩ b.source) z = W₀)
    (hW₁ : ∀ z ∈ W₁, connectedComponentIn (a.source ∩ b.source) z = W₁)
    (hne₀ : W₀.Nonempty) (hne₁ : W₁.Nonempty) (hd : Disjoint W₀ W₁) :
    ∃ s q : NNReal, 0 < s ∧ s ≤ q ∧ q < 1 ∧
      ((b '' W₀ = Ioo q 1 ∧ b '' W₁ = Ioo 0 s) ∨
       (b '' W₀ = Ioo 0 s ∧ b '' W₁ = Ioo q 1)) := by sorry
