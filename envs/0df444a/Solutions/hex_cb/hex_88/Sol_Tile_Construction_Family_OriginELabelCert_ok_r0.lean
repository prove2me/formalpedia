-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.ok_r0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:36:08.171659+00:00
-- url     : https://prove2.me/submissions/c3fb3bc9-7993-44fd-a9aa-3f53c15c90d4

import Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OriginELabelCert
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

theorem sub_snoc (p : List Bool) (b : Bool) (t : T (List Char)) :
    sub (p ++ [b]) t = child b (sub p t) := by
  simp [sub, List.foldl_append]

theorem okT_split (t : T (List Char)) :
    okT t = (okT (child false t) && okT (child true t) && bnd t) := by
  cases t with
  | leaf => rfl
  | node n l v r => simp only [okT, child, bnd, Bool.and_assoc, if_true]; rfl

theorem ok_r0000 : okT (sub [false, false, false, false] charsTree) = true := by decide +kernel

theorem ok_r0001 : okT (sub [false, false, false, true] charsTree) = true := by decide +kernel

theorem ok_r0010 : okT (sub [false, false, true, false] charsTree) = true := by decide +kernel

theorem ok_r0011 : okT (sub [false, false, true, true] charsTree) = true := by decide +kernel

theorem ok_r0100 : okT (sub [false, true, false, false] charsTree) = true := by decide +kernel

theorem ok_r0101 : okT (sub [false, true, false, true] charsTree) = true := by decide +kernel

theorem ok_r0110 : okT (sub [false, true, true, false] charsTree) = true := by decide +kernel

theorem ok_r0111 : okT (sub [false, true, true, true] charsTree) = true := by decide +kernel

theorem bnd_r000 : bnd (sub [false, false, false] charsTree) = true := by decide +kernel

theorem ok_r000 : okT (sub [false, false, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0000, ok_r0001, bnd_r000, Bool.and_self]

theorem bnd_r001 : bnd (sub [false, false, true] charsTree) = true := by decide +kernel

theorem ok_r001 : okT (sub [false, false, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0010, ok_r0011, bnd_r001, Bool.and_self]

theorem bnd_r010 : bnd (sub [false, true, false] charsTree) = true := by decide +kernel

theorem ok_r010 : okT (sub [false, true, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0100, ok_r0101, bnd_r010, Bool.and_self]

theorem bnd_r011 : bnd (sub [false, true, true] charsTree) = true := by decide +kernel

theorem ok_r011 : okT (sub [false, true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r0110, ok_r0111, bnd_r011, Bool.and_self]

theorem bnd_r00 : bnd (sub [false, false] charsTree) = true := by decide +kernel

theorem ok_r00 : okT (sub [false, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r000, ok_r001, bnd_r00, Bool.and_self]

theorem bnd_r01 : bnd (sub [false, true] charsTree) = true := by decide +kernel

theorem ok_r01 : okT (sub [false, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r010, ok_r011, bnd_r01, Bool.and_self]

theorem bnd_r0 : bnd (sub [false] charsTree) = true := by decide +kernel

theorem ok_r0_proof : okT (sub [false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r00, ok_r01, bnd_r0, Bool.and_self]

end Tile.Construction.Family.OriginELabelCert



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OriginELabelCert in
open Lean in
open Elab in
open Command in
open Meta in
open Tile.Checker.IndexTree in
open Tile.Construction.Family.OriginELabelBase (labelAt) in
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree) in
theorem solution :
    okT (sub [false] charsTree) = true :=
  @Tile.Construction.Family.OriginELabelCert.ok_r0_proof
end
