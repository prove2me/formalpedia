-- Prove2me | Theorems.hex_2e.hex_6c.Thm_P2M_Domain_Recursive_RecDecidable__bExistsList_f509c46221c0
-- name    : P2M_Domain_Recursive_RecDecidable__bExistsList_f509c46221c0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:13.692673+00:00
-- url     : https://prove2.me/theorems/2e6c490d-b4cf-41ce-91cd-2eba0d535d39
-- title:
--   P2 M Domain Recursive Rec Decidable  b Exists List f509c46221c0: P2 M Domain Recursive Rec Decidable  b Exists List f509c46221c0
-- statement:
--   **Bounded `∃` over a coded list preserves recursive decidability.** If `q` is a recursively
--   decidable binary relation then `fun c p => ∃ e ∈ decodeList c, q e p` is too. Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1818-L1827
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1818-L1827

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
set_option autoImplicit true
open Domain Domain.Recursive

theorem P2M_Domain_Recursive_RecDecidable__bExistsList_f509c46221c0 {q : ℕ → ℕ → Prop} (hq : RecDecidable₂ q) :
    RecDecidable₂ (fun c p => ∃ e ∈ decodeList c, q e p) := by sorry

alias «Domain».«Recursive».«RecDecidable₂».«bExistsList» := P2M_Domain_Recursive_RecDecidable__bExistsList_f509c46221c0
