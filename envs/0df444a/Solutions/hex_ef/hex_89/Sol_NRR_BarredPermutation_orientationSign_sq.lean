-- Prove2me | solution 1 for NRR.BarredPermutation.orientationSign_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:16:50.933054+00:00
-- url     : https://prove2.me/submissions/7a0902cd-9dcf-410b-9b8d-87d47494d93c

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Theorems.hex_93.hex_bf.Thm_NRR_BarredPermutation_orientationSign_eq_one_or_neg_one

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution (c : BarredPermutation p) :
    c.orientationSign * c.orientationSign = 1 := by
  rcases c.orientationSign_eq_one_or_neg_one with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num
end NRR.BarredPermutation
