-- Prove2me | Theorems.hex_1a.hex_07.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group3
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:40:11.834685+00:00
-- url     : https://prove2.me/theorems/1a0710b5-dfd8-47d0-a5f3-b219327c8939
-- title:
--   Lemma codebook_chars_group3 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group3` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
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

theorem codebook_chars_group3 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock72 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock72) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock73 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock73) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock74 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock74) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock75 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock75) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock76 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock76) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock77 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock77) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock78 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock78) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock79 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock79) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock80 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock80) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock81 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock81) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock82 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock82) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock83 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock83) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock84 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock84) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock85 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock85) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock86 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock86) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock87 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock87) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock88 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock88) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock89 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock89) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock90 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock90) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock91 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock91) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock92 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock92) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock93 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock93) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock94 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock94) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock95 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock95) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
