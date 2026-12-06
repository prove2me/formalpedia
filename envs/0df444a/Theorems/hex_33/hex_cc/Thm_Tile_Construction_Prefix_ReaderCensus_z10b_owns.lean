-- Prove2me | Theorems.hex_33.hex_cc.Thm_Tile_Construction_Prefix_ReaderCensus_z10b_owns
-- name    : Tile.Construction.Prefix.ReaderCensus.z10b_owns
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:53:56.000505+00:00
-- url     : https://prove2.me/theorems/33ccb433-6d37-5833-9eee-16681def2ed4
-- title:
--   Lemma z10b_owns (Prefix.ReaderCensus)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ReaderCensus.z10b_owns` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ReaderCensus`). Source docstring: **Z10B**: a frame-`k` tile with the target on `−z` comes from a source tile receiving `portLabel` on `−z` in the same frame (`cross`), and that source fibre is the odd HEAD LU. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderCensus.lean#L1015

import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

end Z10B

theorem z10b_owns (j k : Fin 4) : Owns j (r5Inventory.family (.z10b k)) := by sorry

end ReaderCensus

end Prefix

end Construction

end Tile
