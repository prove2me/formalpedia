-- Prove2me | Theorems.hex_05.hex_0a.Thm_Erdos274_natCard_eq_iff_cardinalMk_eq
-- name    : Erdos274.natCard_eq_iff_cardinalMk_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:11.387599+00:00
-- url     : https://prove2.me/theorems/050a371a-c8e6-4c57-a8db-5d193cff7f9a
-- title:
--   Erdos274: nat Card eq iff cardinal Mk eq
-- statement:
--   For finite types, equality of natural cardinals and equality of true cardinals agree.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L48-L50
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L48-L50

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {α β : Type u}

theorem Erdos274.natCard_eq_iff_cardinalMk_eq [Finite α] [Finite β] :
    Nat.card α = Nat.card β ↔ #α = #β := by sorry
