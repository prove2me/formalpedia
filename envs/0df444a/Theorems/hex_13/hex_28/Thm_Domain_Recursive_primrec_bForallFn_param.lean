-- Prove2me | Theorems.hex_13.hex_28.Thm_Domain_Recursive_primrec_bForallFn_param
-- name    : Domain.Recursive.primrec_bForallFn_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:00.444409+00:00
-- url     : https://prove2.me/theorems/13286bb9-f48a-515c-81e3-983a3f25a862
-- title:
--   Recursive: primrec b Forall Fn param
-- statement:
--   Parametrized variant of `bForallFn`'s joint primrec (mirrors `primrec_bExistsFn_param`,
--   swapping `selectFn`'s branches to match `bForallFn`'s `1`-base / AND-style step).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1101-L1117
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1101-L1117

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

theorem Domain.Recursive.primrec_bForallFn_param {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    Nat.Primrec (fun t => bForallFn (fun p => g (Nat.pair t.unpair.1.unpair.1 p))
      t.unpair.1.unpair.2 t.unpair.2) := by sorry
