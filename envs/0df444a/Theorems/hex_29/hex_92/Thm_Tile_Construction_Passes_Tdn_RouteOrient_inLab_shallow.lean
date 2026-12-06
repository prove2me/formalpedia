-- Prove2me | Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
-- name    : Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:06:03.333814+00:00
-- url     : https://prove2.me/theorems/2992c0e9-0ec9-4cdb-b683-b079cdaa240a
-- title:
--   Lemma inLab_shallow (Passes.Tdn.RouteOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.RouteOrient`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteOrient.lean#L48

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem inLab_shallow (en : EntR) (hen : en ∈ allE) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow (inLabR en) := by sorry

end RouteOrient

end Tdn

end Passes

end Construction

end Tile
