-- Prove2me | Theorems.hex_17.hex_e6.Thm_NUS_sym2_surj
-- name    : NUS.sym2_surj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:06.583983+00:00
-- url     : https://prove2.me/theorems/17e6ad1c-b11a-4ffb-b261-e6ba2915c671
-- title:
--   NUS: sym2 surj
-- statement:
--   Every element of `Sym2 α` is of the form `s(x, y)`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L23-L24
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L23-L24

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.sym2_surj {α : Type*} (z : Sym2 α) : ∃ x y, z = s(x, y) := by sorry
