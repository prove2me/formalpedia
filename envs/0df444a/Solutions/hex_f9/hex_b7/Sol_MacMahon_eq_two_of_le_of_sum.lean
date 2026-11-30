-- Prove2me | solution 1 for MacMahon.eq_two_of_le_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:28.213348+00:00
-- url     : https://prove2.me/submissions/7cfb0a16-7a95-4487-8251-47eb4d44475b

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
theorem _root_.solution (f : Label → ℕ) (hb : ∀ i, f i ≤ 2)
    (hs : ∑ i, f i = 12) : ∀ i, f i = 2 := by
  have hh : (∑ i, f i) = ∑ _i : Label, 2 := by simpa using hs
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hb j)).mp hh i (Finset.mem_univ i)
end MacMahon
