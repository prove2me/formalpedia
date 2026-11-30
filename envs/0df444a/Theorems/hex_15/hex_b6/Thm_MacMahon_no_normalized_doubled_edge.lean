-- Prove2me | Theorems.hex_15.hex_b6.Thm_MacMahon_no_normalized_doubled_edge
-- name    : MacMahon.no_normalized_doubled_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:46:45.500249+00:00
-- url     : https://prove2.me/theorems/15b6700b-807a-59cb-94b4-325aab9768f8
-- title:
--   Mac Mahon: no normalized doubled edge
-- statement:
--   Partition cover excludes a doubled edge at the normalized position 01.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L68-L79
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L68-L79

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem MacMahon.no_normalized_doubled_edge (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p) : a (0,1) ≠ 2 := by sorry
