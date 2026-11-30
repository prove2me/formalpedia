-- Prove2me | Theorems.hex_1e.hex_ee.Thm_NUS_MinimalNUS_Bt_rank
-- name    : NUS.MinimalNUS.Bt_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:22:24.928229+00:00
-- url     : https://prove2.me/theorems/1eee4801-666b-4fae-a920-79a33e05dcf9
-- title:
--   Minimal NUS: Bt rank
-- statement:
--   The Minimal NUS construction uses the Bt rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L363-L390
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L363-L390

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]

theorem NUS.MinimalNUS.Bt_rank : (Bt S).rank = 2 := by sorry
