-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:39.649153+00:00
-- url     : https://prove2.me/submissions/b770d888-b5d5-4e49-ac70-d7bb5ef9ee8f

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

theorem codebook_chars_raw240 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock240 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock240 := by decide +kernel

theorem codebook_chars_raw241 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock241 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock241 := by decide +kernel

theorem codebook_chars_raw242 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock242 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock242 := by decide +kernel

theorem codebook_chars_raw243 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock243 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock243 := by decide +kernel

theorem codebook_chars_raw244 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock244 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock244 := by decide +kernel

theorem codebook_chars_raw245 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock245 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock245 := by decide +kernel

theorem codebook_chars_raw246 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock246 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock246 := by decide +kernel

theorem codebook_chars_raw247 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock247 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock247 := by decide +kernel

theorem codebook_chars_raw248 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock248 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock248 := by decide +kernel

theorem codebook_chars_raw249 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock249 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock249 := by decide +kernel

theorem codebook_chars_raw250 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock250 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock250 := by decide +kernel

theorem codebook_chars_raw251 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock251 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock251 := by decide +kernel

theorem codebook_chars_raw252 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock252 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock252 := by decide +kernel

theorem codebook_chars_raw253 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock253 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock253 := by decide +kernel

theorem codebook_chars_raw254 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock254 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock254 := by decide +kernel

theorem codebook_chars_raw255 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock255 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock255 := by decide +kernel

theorem codebook_chars_group10_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock240 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock240) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock241 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock241) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock242 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock242) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock243 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock243) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock244 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock244) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock245 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock245) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock246 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock246) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock247 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock247) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock248 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock248) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock249 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock249) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock250 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock250) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock251 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock251) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock252 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock252) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock253 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock253) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock254 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock254) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock255 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock255) :=
  ⟨codebook_chars_raw240, codebook_chars_raw241, codebook_chars_raw242, codebook_chars_raw243, codebook_chars_raw244, codebook_chars_raw245, codebook_chars_raw246, codebook_chars_raw247, codebook_chars_raw248, codebook_chars_raw249, codebook_chars_raw250, codebook_chars_raw251, codebook_chars_raw252, codebook_chars_raw253, codebook_chars_raw254, codebook_chars_raw255⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock240 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock240) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock241 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock241) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock242 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock242) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock243 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock243) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock244 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock244) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock245 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock245) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock246 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock246) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock247 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock247) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock248 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock248) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock249 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock249) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock250 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock250) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock251 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock251) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock252 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock252) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock253 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock253) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock254 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock254) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock255 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock255) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group10_proof
end
