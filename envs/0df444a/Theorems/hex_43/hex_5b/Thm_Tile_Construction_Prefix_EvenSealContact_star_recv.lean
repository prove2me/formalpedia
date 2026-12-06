-- Prove2me | Theorems.hex_43.hex_5b.Thm_Tile_Construction_Prefix_EvenSealContact_star_recv
-- name    : Tile.Construction.Prefix.EvenSealContact.star_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:31:04.092879+00:00
-- url     : https://prove2.me/theorems/435bf560-83ea-422a-b0d2-47058b7a0428
-- title:
--   Lemma star_recv (Prefix.EvenSealContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenSealContact.star_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenSealContact`). Source docstring: Every U* receiver of a framed interior even-seal label is a framed retained even-seal tile presenting the label on the unframed receiving face, the ORIGIN seal tile on `ym` (head edge 5), or a Q6ESTITCH tile (cap edge 14). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenSealContact.lean#L703

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenSealContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem star_recv (turn : Fin 4) (r : SRole) (d : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p) (hl : Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p))) :
    (∃ r', x = frameSeal turn r' ∧
      Tile.Construction.Prefix.SealLN.typedFaces (emb r') d.opposite = some p) ∨
    (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        p = .edge .head 5 ∧
      (turnJ turn).symm (turnJ turn d).opposite = Tile.Checker.TreeStock.ym) ∨
    p = .edge .cap 14 := by sorry

end EvenSealContact

end Prefix

end Construction

end Tile
