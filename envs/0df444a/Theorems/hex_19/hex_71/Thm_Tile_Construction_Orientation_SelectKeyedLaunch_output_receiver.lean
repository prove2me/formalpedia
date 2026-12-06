-- Prove2me | Theorems.hex_19.hex_71.Thm_Tile_Construction_Orientation_SelectKeyedLaunch_output_receiver
-- name    : Tile.Construction.Orientation.SelectKeyedLaunch.output_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:43.589412+00:00
-- url     : https://prove2.me/theorems/19710fc8-b299-5ea5-9fce-a1e0c2bdf69b
-- title:
--   Lemma output_receiver (Orientation.SelectKeyedLaunch)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectKeyedLaunch.output_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectKeyedLaunch`). Source docstring: Every actual receiver of this endpoint's launch over the complete repaired U* is an actual even station with its native input facing us. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedLaunch.lean#L90

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (queryLabel)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence)

open Tile.Construction.Labels.SelExhaustion (σk DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem output_receiver (k : Fin 4) (c : LaunchKey) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : u (output k).opposite = some (query k c)) :
    ∃ o : EvenOccurrence k, u = o.tile ∧ (output k).opposite = o.pred := by sorry

end SelectKeyedLaunch

end Orientation

end Construction

end Tile
