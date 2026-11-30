-- Prove2me | solution 1 for Domain.Recursive.allBinDigitsChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:19.082054+00:00
-- url     : https://prove2.me/submissions/f0c9e4d3-fcdf-4edf-a07b-04e7cca8db09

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
import Theorems.hex_de.hex_3c.Thm_Domain_Recursive_allListChar_le_one

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution (c : ℕ) : allBinDigitsChar c ≤ 1 := by
  unfold allBinDigitsChar; exact allListChar_le_one _ _ _
end Domain.Recursive
