-- Prove2me | Theorems.hex_1b.hex_ed.Thm_Tile_Construction_Travel_TrvStationInverse_travel_station_inverse
-- name    : Tile.Construction.Travel.TrvStationInverse.travel_station_inverse
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:29:42.877527+00:00
-- url     : https://prove2.me/theorems/1bed4f90-31b3-5d6b-892e-17bda49d04c1
-- title:
--   Lemma travel_station_inverse (Travel.TrvStationInverse)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.TrvStationInverse.travel_station_inverse` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.TrvStationInverse`). Source docstring: **The actual TRAVEL station receiver inverse.** An installed TRAVEL tile `t` whose `g`-frame image carries, on the receiving face `rot f en.ind` of the original station entry `en` in the `f`-frame, exactly the entry's receiving label, is the entry's own station tile in the `f`-frame. All station entries of all original contexts `(p, s, b)`, arbitrary original state/bit/parity, the independent frames `f, g`, and every actual TRAVEL stock variant (`ht`) stay quantified; `ht` is used only through `mem_trv_cases`, so the keyed-route roles and the reset tails are handled, not erased. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStationInverse.lean#L154

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe roleTile tail0Tile inR inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

theorem travel_station_inverse (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g t (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    Tile.Construction.Frames.Frozen.tile g t = Tile.Construction.Frames.Frozen.tile f
        (strTile p s b en) := by sorry

end TrvStationInverse

end Travel

end Construction

end Tile
