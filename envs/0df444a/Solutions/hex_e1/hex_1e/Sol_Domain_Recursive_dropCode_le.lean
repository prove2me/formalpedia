-- Prove2me | solution 1 for Domain.Recursive.dropCode_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:00.279783+00:00
-- url     : https://prove2.me/submissions/296c1dfb-c4e6-4578-aeee-854147b3bd04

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
import Theorems.hex_ac.hex_1a.Thm_Domain_Recursive_encodeList_decodeList
import Theorems.hex_d3.hex_63.Thm_Domain_Recursive_dropCode_eq
import Theorems.hex_e2.hex_35.Thm_Domain_Recursive_encodeList_drop_le

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution (n c : ℕ) : dropCode n c ≤ c := by
  have h1 : dropCode n c = encodeList ((decodeList c).drop n) := by
    rw [← dropCode_eq, encodeList_decodeList]
  rw [h1]
  exact le_trans (encodeList_drop_le _ n) (le_of_eq (encodeList_decodeList c))
end Domain.Recursive
