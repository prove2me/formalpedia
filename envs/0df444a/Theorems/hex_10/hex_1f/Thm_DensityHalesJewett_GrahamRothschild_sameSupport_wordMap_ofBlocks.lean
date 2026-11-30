-- Prove2me | Theorems.hex_10.hex_1f.Thm_DensityHalesJewett_GrahamRothschild_sameSupport_wordMap_ofBlocks
-- name    : DensityHalesJewett.GrahamRothschild.sameSupport_wordMap_ofBlocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:34.875443+00:00
-- url     : https://prove2.me/theorems/101f8640-a07b-5c11-966e-d52749369440
-- title:
--   Graham Rothschild: same Support word Map of Blocks
-- statement:
--   The support of a word substituted into `ofBlocks` is the union of the blocks indexed by the
--   support of that word.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L79-L104
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L79-L104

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

theorem DensityHalesJewett.GrahamRothschild.sameSupport_wordMap_ofBlocks (x : Fin m → Option α) (J : Finset (Fin m))
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by sorry
