-- Prove2me | Theorems.hex_47.hex_31.Thm_NUS_MinimalNUS_exists_minimal_rectangle
-- name    : NUS.MinimalNUS.exists_minimal_rectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:21:33.518991+00:00
-- url     : https://prove2.me/theorems/47319891-f1ea-41cb-b9a5-57216094d0ac
-- title:
--   Minimal NUS: exists minimal rectangle
-- statement:
--   Every invariant rectangle contains one minimal under taking nonempty invariant
--   subrectangles.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L401-L431
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L401-L431

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.exists_minimal_rectangle (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y) :
    ∃ X' Y', X' ⊆ X ∧ Y' ⊆ Y ∧ X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y') ∧
      ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
        (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') →
        X'' = X' ∧ Y'' = Y' := by sorry
