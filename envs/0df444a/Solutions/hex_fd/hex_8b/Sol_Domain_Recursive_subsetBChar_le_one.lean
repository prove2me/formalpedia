-- Prove2me | solution 1 for Domain.Recursive.subsetBChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:39.85055+00:00
-- url     : https://prove2.me/submissions/7c3dcc9e-125f-4a44-baaa-9f7e01420303

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_2f.hex_97.Thm_Domain_Recursive_bForallFn_le_one

set_option autoImplicit true
open Domain Domain.Recursive
open Scott1980.Neighborhood Exercise722
namespace Domain.Recursive
theorem _root_.solution (fuel c1 c2 : ℕ) : subsetBChar fuel c1 c2 ≤ 1 := by
  unfold subsetBChar; exact bForallFn_le_one _ _ _
end Domain.Recursive
