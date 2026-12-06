-- Prove2me | Theorems.hex_22.hex_f1.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_sep_odd
-- name    : Tile.Construction.Family.OwnedFamCbp.cbp_sep_odd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:37.333896+00:00
-- url     : https://prove2.me/theorems/22f1013d-28ea-5849-bf0c-acf8c597c571
-- title:
--   Lemma cbp_sep_odd (Family.OwnedFamCbp)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamCbp.cbp_sep_odd` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamCbp`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamCbp.lean#L200

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamCbp

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem cbp_sep_odd : ∀ p ∈ cbpStems, Sep p HOdd := by sorry

end OwnedFamCbp

end Family

end Construction

end Tile
