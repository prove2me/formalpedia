-- Prove2me | Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
-- name    : Tile.Construction.Family.OwnedFamCbp.cbp_grammar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:45.132254+00:00
-- url     : https://prove2.me/theorems/23edd333-32c2-574d-b31c-ed322e5a4d2d
-- title:
--   Lemma cbp_grammar (Family.OwnedFamCbp)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamCbp.cbp_grammar` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamCbp`). Source docstring: **CBP**: every face label has a stem of `cbpStems`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamCbp.lean#L190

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

theorem cbp_grammar (side : Fin 4) : StemGrammar cbpStems (Inv.family (.cbp side)) := by sorry

end OwnedFamCbp

end Family

end Construction

end Tile
