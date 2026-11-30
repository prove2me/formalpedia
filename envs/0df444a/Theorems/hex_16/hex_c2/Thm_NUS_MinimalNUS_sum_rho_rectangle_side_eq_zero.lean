-- Prove2me | Theorems.hex_16.hex_c2.Thm_NUS_MinimalNUS_sum_rho_rectangle_side_eq_zero
-- name    : NUS.MinimalNUS.sum_rho_rectangle_side_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:19:36.399406+00:00
-- url     : https://prove2.me/theorems/16c2a254-4d2b-48ab-991f-6bd8f1c74281
-- title:
--   Minimal NUS: sum rho rectangle side eq zero
-- statement:
--   A collision row inside an invariant disjoint rectangle has coordinate sum zero on
--   each of the two sides separately.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L317-L335
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L317-L335

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.sum_rho_rectangle_side_eq_zero (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y)
    (t : ↑(rectangle X Y)) :
    (∑ k ∈ X, S.rho P t.1 k = 0) ∧ (∑ k ∈ Y, S.rho P t.1 k = 0) := by sorry
