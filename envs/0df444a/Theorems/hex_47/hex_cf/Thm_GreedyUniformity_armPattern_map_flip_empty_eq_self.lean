-- Prove2me | Theorems.hex_47.hex_cf.Thm_GreedyUniformity_armPattern_map_flip_empty_eq_self
-- name    : GreedyUniformity.armPattern_map_flip_empty_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:54.559082+00:00
-- url     : https://prove2.me/theorems/47cfb662-d806-54a0-9484-7e6c58143571
-- title:
--   Greedy Uniformity: arm Pattern map flip empty eq self
-- statement:
--   The Greedy Uniformity construction uses the arm Pattern map flip empty eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L207-L216
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L207-L216

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}

theorem GreedyUniformity.armPattern_map_flip_empty_eq_self
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hpat : mixedSpiderArmPattern order = ∅) :
    mixedSpiderArmPattern
        (order.map (mixedSpiderArmFlip (l := l) S)) = S := by sorry
