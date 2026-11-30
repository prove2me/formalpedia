-- Prove2me | solution 1 for Domain.Recursive.takeCode_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:56.402834+00:00
-- url     : https://prove2.me/submissions/e7ba57d0-08de-4ffd-881d-962b4610e585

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
import Theorems.hex_5d.hex_db.Thm_Domain_Recursive_takeCode_eq
import Theorems.hex_d4.hex_c6.Thm_Domain_Recursive_encodeList_take_le

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution (n c : ℕ) : takeCode n c ≤ c := by
  have h1 : takeCode n c = encodeList ((decodeList c).take n) := by
    rw [← takeCode_eq, encodeList_decodeList]
  rw [h1]
  exact le_trans (encodeList_take_le _ n) (le_of_eq (encodeList_decodeList c))
end Domain.Recursive
