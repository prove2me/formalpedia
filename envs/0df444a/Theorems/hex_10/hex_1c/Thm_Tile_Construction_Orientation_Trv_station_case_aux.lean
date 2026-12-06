-- Prove2me | Theorems.hex_10.hex_1c.Thm_Tile_Construction_Orientation_Trv_station_case_aux
-- name    : Tile.Construction.Orientation.Trv.station_case_aux
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:49:13.571922+00:00
-- url     : https://prove2.me/theorems/101cd7e4-1125-5e41-8dc2-16024304abb8
-- title:
--   Lemma station_case_aux (Orientation.Trv)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Trv.station_case_aux` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Trv`). Source docstring: **The station clause**, from the dormant-reset exclusion. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Trv.lean#L1162

import Definitions.hex_72.hex_cf.Def_Tile_Construction_Orientation_Trv
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

theorem station_case_aux
    (hdr : ∀ (f : Fin 4) (p : Parity) (q : State), (∀ k : Key, finalKey q ≠ some (.live k)) →
      ∀ u, u ∈ starInventory.stock →
        u (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
          some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)))
    (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    Case (.station f p s b en hen hmem) := by sorry

end Trv

end Orientation

end Construction

end Tile
