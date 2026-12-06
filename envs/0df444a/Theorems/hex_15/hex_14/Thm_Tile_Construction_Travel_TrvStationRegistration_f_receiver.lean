-- Prove2me | Theorems.hex_15.hex_14.Thm_Tile_Construction_Travel_TrvStationRegistration_f_receiver
-- name    : Tile.Construction.Travel.TrvStationRegistration.f_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:30:47.561434+00:00
-- url     : https://prove2.me/theorems/1514a54f-fcac-43de-8948-ba5c96d83b68
-- title:
--   Lemma f_receiver (Travel.TrvStationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.TrvStationRegistration.f_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.TrvStationRegistration`). Source docstring: Nongate receiving ownership for the complete original F union. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvStationRegistration.lean#L701

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace SourceGrammar

end SourceGrammar

theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q)
    (face : t (rot f en.ind) = Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
        (rot f en.ind)) :
    t = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by sorry

end TrvStationRegistration

end Travel

end Construction

end Tile
