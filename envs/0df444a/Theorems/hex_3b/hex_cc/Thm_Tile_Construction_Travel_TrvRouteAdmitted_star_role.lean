-- Prove2me | Theorems.hex_3b.hex_cc.Thm_Tile_Construction_Travel_TrvRouteAdmitted_star_role
-- name    : Tile.Construction.Travel.TrvRouteAdmitted.star_role
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:05:14.594045+00:00
-- url     : https://prove2.me/theorems/3bccc915-d15c-5c3e-a1ce-7fca21d2ddd6
-- title:
--   Lemma star_role (Travel.TrvRouteAdmitted)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.TrvRouteAdmitted.star_role` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.TrvRouteAdmitted`). Source docstring: **The whole-star keyed-role inverse.** A whole-stock tile that carries the actual nonlaunch port spelling on the role input face *is* the actual role tile in the queried frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvRouteAdmitted.lean#L849

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

theorem star_role (p : Parity) (k : Key) (role : Role) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    u = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) := by sorry

end TrvRouteAdmitted

end Travel

end Construction

end Tile
