-- Prove2me | Theorems.hex_2e.hex_75.Thm_Tile_Construction_Probe_Instance_seed_check
-- name    : Tile.Construction.Probe.Instance.seed_check
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:52:30.331368+00:00
-- url     : https://prove2.me/theorems/2e7558d4-cc3a-425d-a888-b89f25fb57fc
-- title:
--   Lemma seed_check (Probe.Instance)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.Instance.seed_check` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.Instance`). Source docstring: The seed certificate: stock rows, distinct cells, a bonded spanning tree. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Instance.lean#L93

import Definitions.hex_89.hex_a6.Def_Tile_Construction_Prefix_ReaderInstance
import Definitions.hex_3f.hex_5b.Def_Tile_Construction_Prefix_ReaderProbeSeed
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.Instance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf)

theorem seed_check :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf probeSeedCells)
      (treeOf probeSeedCells probeSeedParents) = true := by sorry

end Instance

end Probe

end Construction

end Tile
