-- Prove2me | Theorems.hex_12.hex_d9.Thm_GreedyUniformity_swap_mem_iff_of_mem
-- name    : GreedyUniformity.swap_mem_iff_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:32.498933+00:00
-- url     : https://prove2.me/theorems/12d96e94-bbdd-5268-b93e-c2900897b141
-- title:
--   Greedy Uniformity: swap mem iff of mem
-- statement:
--   The Greedy Uniformity construction uses the swap mem iff of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L103-L117
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L103-L117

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

theorem GreedyUniformity.swap_mem_iff_of_mem
    {R : Finset V} {a b x : V} (ha : a ∈ R) (hb : b ∈ R) :
    Equiv.swap a b x ∈ R ↔ x ∈ R := by sorry
