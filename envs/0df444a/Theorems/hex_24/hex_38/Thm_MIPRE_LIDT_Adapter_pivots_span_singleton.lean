-- Prove2me | Theorems.hex_24.hex_38.Thm_MIPRE_LIDT_Adapter_pivots_span_singleton
-- name    : MIPRE.LIDT.Adapter.pivots_span_singleton
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-16T23:13:06.176233+00:00
-- url     : https://prove2.me/theorems/24386526-9cd7-490b-8bd7-eac4fd26c39e
-- title:
--   The pivot set of any line is its direction's first nonzero coordinate
-- statement:
--   A statement of the module `MIPRE.Background.LIDT.Adapter.Geometry` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The seeded-CL adapter, part 1: the two games describe the same lines. The seeded CL test `MIPRE.LIDT.CL.clGame` and the canonical-line test `MIPRE.LIDT.lidtGame` present a line differently, and the adapter of `planning/lidt-cl-adapter.md` has to know that the two presentations agree where they should. This file settles the axis-parallel case, which is the one that needs the canonical representative of `def:cl-canonical` to be *computed* rather than used abstractly. The seeded test's base point for direction `w` is `rep w u = canonLin (span {w}) u`, the canonical linear map with kernel `span…
--
--   The pivot set of any line is its direction's first nonzero coordinate.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.LIDT
--   open MIPRE.LIDT.Adapter
--   open Finset Submodule Module MIPRE.CL
--   variable {F : Type*} [Field F] {n : ℕ}
--   variable [DecidableEq F]
--
--   theorem MIPRE.LIDT.Adapter.pivots_span_singleton {w : Fin n → F} (hw : ∃ j, w j ≠ 0) :
--       pivots (span F {w}) = {Fin.find (fun j => w j ≠ 0) hw}
--   ```
--
--   **Formalization Note** `MIPRE.LIDT.Adapter.pivots_span_singleton` is declared in `MIPRE/Background/LIDT/Adapter/Geometry.lean`, lines 382–417. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/LIDT/Adapter/Geometry.lean#L382-L417

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry

open MIPRE
open MIPRE.LIDT
open MIPRE.LIDT.Adapter
open Finset Submodule Module MIPRE.CL
variable {F : Type*} [Field F] {n : ℕ}
variable [DecidableEq F]

theorem MIPRE.LIDT.Adapter.pivots_span_singleton {w : Fin n → F} (hw : ∃ j, w j ≠ 0) :
    pivots (span F {w}) = {Fin.find (fun j => w j ≠ 0) hw} := by sorry
