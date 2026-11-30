-- Prove2me | Theorems.hex_07.hex_22.Thm_P2M_Domain_Recursive_primrec_mul__6ad2f675198e
-- name    : P2M_Domain_Recursive_primrec_mul__6ad2f675198e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:23.6901+00:00
-- url     : https://prove2.me/theorems/0722c701-ca31-5689-a9a6-d96e2c916fa6
-- title:
--   P2 M Domain Recursive primrec mul  6ad2f675198e: P2 M Domain Recursive primrec mul  6ad2f675198e
-- statement:
--   `fun n => f n * g n` is primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L305-L308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L305-L308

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

theorem P2M_Domain_Recursive_primrec_mul__6ad2f675198e {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) :
    Nat.Primrec (fun n => f n * g n) := by sorry

alias «Domain».«Recursive».«primrec_mul₂» := P2M_Domain_Recursive_primrec_mul__6ad2f675198e
