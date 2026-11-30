-- Prove2me | Theorems.hex_1f.hex_a2.Thm_P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
-- name    : P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:02.438732+00:00
-- url     : https://prove2.me/theorems/1fa21961-b9b2-579d-afc6-bc264490128f
-- title:
--   P2 M Domain Recursive fold Code eq  b041ea14caa0: P2 M Domain Recursive fold Code eq  b041ea14caa0
-- statement:
--   **Correctness of `foldCode` on an arbitrary code.** `foldCode` over any natural `c` equals the
--   `List.foldl` over the list `c` decodes to.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L774-L778
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L774-L778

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

theorem P2M_Domain_Recursive_foldCode_eq__b041ea14caa0 (stp : ℕ → ℕ) (params z c : ℕ) :
    foldCode stp params z c
      = List.foldl (fun acc x => stp (Nat.pair x (Nat.pair acc params))) z (decodeList c) := by sorry

alias «Domain».«Recursive».«foldCode_eq'» := P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
