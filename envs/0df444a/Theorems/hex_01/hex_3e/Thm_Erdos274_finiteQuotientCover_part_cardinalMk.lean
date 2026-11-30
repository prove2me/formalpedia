-- Prove2me | Theorems.hex_01.hex_3e.Thm_Erdos274_finiteQuotientCover_part_cardinalMk
-- name    : Erdos274.finiteQuotientCover_part_cardinalMk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:26.645927+00:00
-- url     : https://prove2.me/theorems/013eedda-e95f-46d0-a166-05bfd2ce3e01
-- title:
--   Erdos274: finite Quotient Cover part cardinal Mk
-- statement:
--   Exact cardinal formula for every part after descent to the common-core quotient.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L95-L102
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L95-L102

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.finiteQuotientCover_part_cardinalMk
    (P : Group.ExactCovering G ι) (i : ι) :
    #(P.parts i) = #(P.finiteQuotientCover.parts i) * #P.commonCore := by sorry
