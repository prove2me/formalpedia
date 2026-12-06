-- Prove2me | Theorems.hex_2a.hex_7d.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group6
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:38:19.538018+00:00
-- url     : https://prove2.me/theorems/2a7d4047-8b4f-464a-a376-f02d60461898
-- title:
--   Lemma codebook_chars_group6 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group6` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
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

theorem codebook_chars_group6 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock144 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock144) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock145 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock145) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock146 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock146) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock147 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock147) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock148 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock148) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock149 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock149) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock150 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock150) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock151 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock151) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock152 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock152) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock153 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock153) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock154 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock154) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock155 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock155) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock156 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock156) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock157 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock157) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock158 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock158) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock159 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock159) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock160 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock160) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock161 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock161) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock162 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock162) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock163 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock163) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock164 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock164) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock165 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock165) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock166 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock166) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock167 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock167) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
