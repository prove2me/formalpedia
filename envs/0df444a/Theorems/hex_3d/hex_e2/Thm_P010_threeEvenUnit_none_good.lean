-- Prove2me | Theorems.hex_3d.hex_e2.Thm_P010_threeEvenUnit_none_good
-- name    : P010.threeEvenUnit_none_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T19:40:21.949175+00:00
-- url     : https://prove2.me/theorems/3de28f76-8c17-4064-b9d1-d5b8b799927f
-- title:
--   P010: three Even Unit none good
-- statement:
--   With no unmatched intermediate class, class 3 itself provides
--   an even-ended core unit.
--
--   Source: https://github.com/gsidoine/coprime-adjacencies-lean/blob/4ccf4a1d94ccf83473bcacf87ddd9117274ec945/CoprimeAdjacencies/Proof.lean#L1613-L1619
-- source:
--   https://github.com/gsidoine/coprime-adjacencies-lean/blob/4ccf4a1d94ccf83473bcacf87ddd9117274ec945/CoprimeAdjacencies/Proof.lean#L1613-L1619

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
set_option autoImplicit true
@[expose] public section
public section
open P010

theorem P010.threeEvenUnit_none_good (n : ℕ) (hn : 12 ≤ n) :
    NonCoprimeChain (threeEvenUnit n none) ∧
      EvenEnded (threeEvenUnit n none) := by sorry
