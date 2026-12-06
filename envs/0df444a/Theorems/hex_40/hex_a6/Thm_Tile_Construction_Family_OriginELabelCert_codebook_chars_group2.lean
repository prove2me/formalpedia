-- Prove2me | Theorems.hex_40.hex_a6.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group2
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:30:34.256043+00:00
-- url     : https://prove2.me/theorems/40a69931-d003-4e0a-a4b3-0b93c99c51cb
-- title:
--   Lemma codebook_chars_group2 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group2` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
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

theorem codebook_chars_group2 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock48 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock48) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock49 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock49) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock50 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock50) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock51 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock51) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock52 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock52) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock53 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock53) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock54 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock54) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock55 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock55) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock56 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock56) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock57 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock57) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock58 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock58) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock59 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock59) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock60 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock60) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock61 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock61) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock62 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock62) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock63 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock63) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock64 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock64) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock65 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock65) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock66 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock66) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock67 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock67) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock68 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock68) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock69 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock69) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock70 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock70) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock71 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock71) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
