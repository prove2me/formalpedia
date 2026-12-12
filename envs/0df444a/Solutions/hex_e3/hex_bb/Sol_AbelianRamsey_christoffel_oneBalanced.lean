-- Prove2me | solution 1 for AbelianRamsey.christoffel_oneBalanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:24:30.117358+00:00
-- url     : https://prove2.me/submissions/0c5dd725-81a2-440b-bdea-1b89a42466f9

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_34.hex_43.Thm_AbelianRamsey_christoffel_blockWt_bounds

open AbelianRamsey

theorem solution (r p c n : Nat) (hr : 1 ≤ r) :
    IsCBalanced (christoffelS r p c) n 1 := by
  intro m i j _ _ _
  have hi := christoffel_blockWt_bounds r p c i m hr
  have hj := christoffel_blockWt_bounds r p c j m hr
  omega
