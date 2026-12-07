-- Prove2me | solution 2 for Scott1980.Neighborhood.decodeRat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:32.135211+00:00
-- url     : https://prove2.me/submissions/5f0222a1-164a-448b-914f-4f0aadae497b

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
theorem solution (c : ℕ) :
    decodeRat c = mkRat ((qNumP c : ℤ) - (qNumN c : ℤ)) (qDen c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
