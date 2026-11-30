-- Prove2me | Theorems.hex_25.hex_da.Thm_NUS_MinimalNUS_sum_sq_rho_rectangle_le_four
-- name    : NUS.MinimalNUS.sum_sq_rho_rectangle_le_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:19:57.968408+00:00
-- url     : https://prove2.me/theorems/25dad961-b042-4732-842f-8aad4d165b58
-- title:
--   Minimal NUS: sum sq rho rectangle le four
-- statement:
--   A rectangle collision row has Euclidean norm at most `2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L338-L370
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L338-L370

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.sum_sq_rho_rectangle_le_four (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y)
    (t : ↑(rectangle X Y)) :
    ∑ k, (((S.rho P t.1 k : ℤ) : ℝ) ^ 2) ≤ 4 := by sorry
