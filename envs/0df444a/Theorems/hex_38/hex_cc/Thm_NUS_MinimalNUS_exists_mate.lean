-- Prove2me | Theorems.hex_38.hex_cc.Thm_NUS_MinimalNUS_exists_mate
-- name    : NUS.MinimalNUS.exists_mate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:01:42.604491+00:00
-- url     : https://prove2.me/theorems/38cc5798-8804-42b0-9adf-3781ffa227e6
-- title:
--   Minimal NUS: exists mate
-- statement:
--   Since `A` has no unique sum, every index pair has a distinct index pair with the
--   same sum: the fibers of `σ` all have at least two elements.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L105-L117
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L105-L117

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.exists_mate (t : Sym2 (Fin n)) :
    ∃ t' : Sym2 (Fin n), t' ≠ t ∧ S.sumMap t' = S.sumMap t := by sorry
