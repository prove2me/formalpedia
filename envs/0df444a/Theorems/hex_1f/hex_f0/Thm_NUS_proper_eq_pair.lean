-- Prove2me | Theorems.hex_1f.hex_f0.Thm_NUS_proper_eq_pair
-- name    : NUS.proper_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:05.487028+00:00
-- url     : https://prove2.me/theorems/1ff08d9e-d2c3-5f75-91f6-59a07f2a05fa
-- title:
--   NUS: proper eq pair
-- statement:
--   The NUS construction uses the proper eq pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L435-L437
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L435-L437

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.proper_eq_pair {V : Type*} {i j : V} {ν : Multiset V}
    (h : IsProperDeparture i j ν) : ∃ a b, ν = {a, b} := by sorry
