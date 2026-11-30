-- Prove2me | Theorems.hex_1d.hex_d7.Thm_NUS_MinimalNUS_rho_apply_eq_zero
-- name    : NUS.MinimalNUS.rho_apply_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:55.801553+00:00
-- url     : https://prove2.me/theorems/1dd72a0d-6a50-4217-95e6-bdb88039d6a1
-- title:
--   Minimal NUS: rho apply eq zero
-- statement:
--   Collision rows of rectangle pairs vanish outside the four endpoints.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L308-L313
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L308-L313

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.rho_apply_eq_zero (S : MinimalNUS p n) (P : S.Pairing) {i j i' j' k : Fin n}
    (hEq : P.μ s(i, j) = s(i', j')) (h1 : k ≠ i) (h2 : k ≠ j) (h3 : k ≠ i') (h4 : k ≠ j') :
    S.rho P s(i, j) k = 0 := by sorry
