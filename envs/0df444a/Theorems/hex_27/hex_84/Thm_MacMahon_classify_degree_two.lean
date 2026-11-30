-- Prove2me | Theorems.hex_27.hex_84.Thm_MacMahon_classify_degree_two
-- name    : MacMahon.classify_degree_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:52:05.713136+00:00
-- url     : https://prove2.me/theorems/2784e439-acd5-5d18-a907-f1bb2ea9836b
-- title:
--   Mac Mahon: classify degree two
-- statement:
--   Complete classification using two local configurations, up to relabelling.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L113-L148
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L113-L148

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators

theorem MacMahon.classify_degree_two (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p) :
    ∃ b : Fin 10, a = winner b := by sorry
