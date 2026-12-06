-- Prove2me | Theorems.hex_3e.hex_d1.Thm_Tile_Construction_Passes_Lift_LftTravelReceiver_incoming_char7
-- name    : Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:22:23.972102+00:00
-- url     : https://prove2.me/theorems/3ed15779-da9d-4be1-9b3d-bb8ae8375625
-- title:
--   Lemma incoming_char7 (Passes.Lift.LftTravelReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.LftTravelReceiver`). Source docstring: `Char7` of the actual incoming label is one of `n`, `g`, `e` — in particular never `r`, because the reset class would force `inLab en = .reset`, which `inOK` rejects. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftTravelReceiver.lean#L69

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelReceiver

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG ShapeFacts)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inOK inLab)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft RecvLift RecvCopy StationFace RouteFace)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Lift.CopyFamily (lftFamily copyFamily nextLaunch setLastLaunch orderedPass shearedPass copySpell copyTile copyStationPiece modeSpell sourceBits WordIndex Pass Mode)

open Tile.Construction.Passes.Lift.Lft1Shear (lift1Family setFace)

open Tile.Construction.Passes.Lift.Lft1Route (routePieceN)

theorem incoming_char7 (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    Tile.Construction.Travel.TrvLabelDir.Char7 'n' (spellG (tag p s b (inLab en))) ∨
      Tile.Construction.Travel.TrvLabelDir.Char7 'g' (spellG (tag p s b (inLab en))) ∨
        Tile.Construction.Travel.TrvLabelDir.Char7 'e' (spellG (tag p s b (inLab en))) := by sorry

end LftTravelReceiver

end Lift

end Passes

end Construction

end Tile
