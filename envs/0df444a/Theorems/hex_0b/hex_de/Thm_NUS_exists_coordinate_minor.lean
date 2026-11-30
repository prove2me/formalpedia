-- Prove2me | Theorems.hex_0b.hex_de.Thm_NUS_exists_coordinate_minor
-- name    : NUS.exists_coordinate_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:12:21.776727+00:00
-- url     : https://prove2.me/theorems/0bde03a4-de5b-4dd3-b1b8-406b751470ca
-- title:
--   NUS: exists coordinate minor
-- statement:
--   Independent rows yield a nonsingular square coordinate minor.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L174-L200
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L174-L200

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.exists_coordinate_minor {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {d : ℕ} (g : Fin d → (κ → F)) (hg : LinearIndependent F g) :
    ∃ c : Fin d ↪ κ, (Matrix.of fun i j => g i (c j)).det ≠ 0 := by sorry
