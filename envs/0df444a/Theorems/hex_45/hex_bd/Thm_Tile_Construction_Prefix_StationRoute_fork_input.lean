-- Prove2me | Theorems.hex_45.hex_bd.Thm_Tile_Construction_Prefix_StationRoute_fork_input
-- name    : Tile.Construction.Prefix.StationRoute.fork_input
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:54:51.667215+00:00
-- url     : https://prove2.me/theorems/45bd0c23-2b4d-5ae9-90cd-d5a0f522f4e5
-- title:
--   Lemma fork_input (Prefix.StationRoute)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StationRoute.fork_input` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StationRoute`). Source docstring: The terminal fork's designated input is `xm`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean#L303

import Definitions.hex_f3.hex_68.Def_Tile_Construction_Prefix_StationRoute_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem fork_input (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hlast : k + 1 = (route s b).length) : inDir s b k = xm := by sorry

end StationRoute

end Prefix

end Construction

end Tile
