-- Prove2me | Theorems.hex_32.hex_01.Thm_GreedyUniformity_firstInFinset_eq_iff
-- name    : GreedyUniformity.firstInFinset_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:18.17753+00:00
-- url     : https://prove2.me/theorems/32013d02-753f-5b3f-80d8-09d18169ef0f
-- title:
--   Greedy Uniformity: first In Finset eq iff
-- statement:
--   On a complete order, firstInFinset = a is equivalent to a preceding
--   every other member of the finite set.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L66-L101
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L66-L101

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.firstInFinset_eq_iff
    (R : Finset V) (hR : R.Nonempty)
    {order : List V} (horder : IsVertexOrder order) (a : V) :
    firstInFinset R hR order = a ↔
      a ∈ R ∧ ∀ b ∈ R, b ≠ a → Precedes order a b := by sorry
