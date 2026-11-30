-- Prove2me | Theorems.hex_33.hex_25.Thm_MacMahon_symmetric_of_degree_two
-- name    : MacMahon.symmetric_of_degree_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:39:23.191434+00:00
-- url     : https://prove2.me/theorems/33251aac-2388-5b95-bf2c-b9b0591cb8c8
-- title:
--   Mac Mahon: symmetric of degree two
-- statement:
--   Degree two and reciprocal support force reciprocal multiplicities.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Structure.lean#L13-L39
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Structure.lean#L13-L39

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators

theorem MacMahon.symmetric_of_degree_two (a : Inventory)
    (hr : ∀ i, row a i = 2) (hc : ∀ i, col a i = 2)
    (hb : ∀ i j, a (j,i) ≤ 2 * a (i,j)) : ∀ i j, a (i,j) = a (j,i) := by sorry
