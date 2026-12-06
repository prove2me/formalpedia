-- Prove2me | Theorems.hex_47.hex_99.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group1
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:09.458646+00:00
-- url     : https://prove2.me/theorems/47992ef8-9143-4aa9-b713-6895130e36d3
-- title:
--   Lemma codebook_chars_group1 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group1` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginELabelCert.lean

import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase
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
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

theorem codebook_chars_group1 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock24 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock24) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock25 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock25) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock26 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock26) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock27 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock27) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock28 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock28) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock29 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock29) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock30 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock30) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock31 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock31) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock32 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock32) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock33 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock33) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock34 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock34) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock35 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock35) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock36 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock36) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock37 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock37) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock38 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock38) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock39 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock39) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock40 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock40) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock41 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock41) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock42 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock42) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock43 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock43) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock44 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock44) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock45 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock45) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock46 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock46) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock47 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock47) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
