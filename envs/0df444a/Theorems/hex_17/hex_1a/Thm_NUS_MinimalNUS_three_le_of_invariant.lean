-- Prove2me | Theorems.hex_17.hex_1a.Thm_NUS_MinimalNUS_three_le_of_invariant
-- name    : NUS.MinimalNUS.three_le_of_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:20:08.899959+00:00
-- url     : https://prove2.me/theorems/171ac567-8892-4aee-8699-72ae14c099be
-- title:
--   Minimal NUS: three le of invariant
-- statement:
--   A `μ`-invariant rectangle has at least three vertices: a `1 × 1` rectangle would force
--   `μ` to fix its unique pair.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L383-L397
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L383-L397

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.three_le_of_invariant (S : MinimalNUS p n) (P : S.Pairing) {X' Y' : Finset (Fin n)}
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y') :
    3 ≤ X'.card + Y'.card := by sorry
