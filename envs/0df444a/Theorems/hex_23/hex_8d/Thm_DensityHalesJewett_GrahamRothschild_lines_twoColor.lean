-- Prove2me | Theorems.hex_23.hex_8d.Thm_DensityHalesJewett_GrahamRothschild_lines_twoColor
-- name    : DensityHalesJewett.GrahamRothschild.lines_twoColor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:43.680896+00:00
-- url     : https://prove2.me/theorems/238d7ae8-e7f5-49c7-a2d7-8d5c51140a58
-- title:
--   Graham Rothschild: lines two Color
-- statement:
--   The two-color form of Graham--Rothschild used by the density argument.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L183-L203
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L183-L203

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}

theorem DensityHalesJewett.GrahamRothschild.lines_twoColor (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α]
    (m n : ℕ)
    (hn : bound (Fintype.card α) 2 m ≤ n)
    (L : Finset (Combinatorics.Line α (Fin n))) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      (∀ l : Combinatorics.Line α (Fin m), Subspace.mapLine V l ∈ L) ∨
        (∀ l : Combinatorics.Line α (Fin m), Subspace.mapLine V l ∉ L) := by sorry
