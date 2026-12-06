-- Prove2me | Theorems.hex_0c.hex_d2.Thm_Tile_Construction_Return_KeyedFibre_station_keyed
-- name    : Tile.Construction.Return.KeyedFibre.station_keyed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:51:14.522692+00:00
-- url     : https://prove2.me/theorems/0cd221f8-c480-5969-8000-17cb774ce74d
-- title:
--   Lemma station_keyed (Return.KeyedFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedFibre.station_keyed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedFibre`). Source docstring: **The station part** (both parities): a framed station tile with a keyed non-launch face is a key head, on its `+z` face, with port `tailEdge 0`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedFibre.lean#L500

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

theorem station_keyed (side : Fin 4)
    (u : PhysicalTile 3 (Bool × Label)) (hu : u ∈ (Tile.Construction.Passes.Cbp.Elbow.cbp
        side).stock)
    (e : Direction 3) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (he : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) u) e =
        some (keyedLabel side p κ π)) :
    π = .tailEdge 0 ∧ (σ side).symm e = Tile.Construction.Family.SelectKeyedRoute.zp := by sorry

end Fibre

end KeyedFibre

end Return

end Construction

end Tile
