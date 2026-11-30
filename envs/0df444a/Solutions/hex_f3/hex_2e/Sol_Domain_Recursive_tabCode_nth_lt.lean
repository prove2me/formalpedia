-- Prove2me | solution 1 for Domain.Recursive.tabCode_nth_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:35.752884+00:00
-- url     : https://prove2.me/submissions/ed4b15ca-352a-4db1-a6f0-b3346ed2f96e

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
import Theorems.hex_7c.hex_ff.Thm_Domain_Recursive_nthCode_eq
import Theorems.hex_d2.hex_6a.Thm_Domain_Recursive_decodeList_tabCode
import Theorems.hex_d8.hex_16.Thm_Domain_Recursive_getD_map_range_cf

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution {g : ℕ → ℕ} {B p i : ℕ} (hi : i < B) (d : ℕ) :
    nthCode (tabCode g (Nat.pair B p) B) i d = g (Nat.pair i p) := by
  rw [nthCode_eq, decodeList_tabCode, getD_map_range_cf]; exact hi
end Domain.Recursive
