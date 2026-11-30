-- Prove2me | solution 1 for MacMahon.total_cols
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:21.471954+00:00
-- url     : https://prove2.me/submissions/ed2b1669-3be9-4195-9596-427875df7a82

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) : total a = ∑ j, col a j := by
  simp only [total, col, Fintype.sum_prod_type]
  exact Finset.sum_comm
end MacMahon
