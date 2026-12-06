-- Prove2me | Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
-- name    : Tile.Construction.Family.OwnedFamGroupB.seed_grammar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:51.524566+00:00
-- url     : https://prove2.me/theorems/118f3f07-420d-5805-bad8-ae1e996dcb7d
-- title:
--   Lemma seed_grammar (Family.OwnedFamGroupB)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamGroupB.seed_grammar` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamGroupB`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamGroupB.lean#L122

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

theorem seed_grammar : StemGrammar seedStems (Inv.family .seed) := by sorry

end Seed

end OwnedFamGroupB

end Family

end Construction

end Tile
