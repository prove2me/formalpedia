-- Prove2me | solution 1 for Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T01:46:49.222512+00:00
-- url     : https://prove2.me/submissions/08b1ec56-b1c0-4e57-a795-c4ae70629ed8

import Definitions.hex_54.hex_1f.Def_Tile_Construction_FrameZero_ApexSeamCatalogProduction
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

set_option backward.isDefEq.respectTransparency false in
theorem mem_r5InventorySeam_stock_iff_proof (t : PhysicalTile 3 String) :
    t ∈ r5InventorySeam.stock ↔
      (t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t =
          seamFork j p := by
    simpa only [r5InventorySeam] using
      (mem_seamStock_iff Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) t)

end Tile.Construction.FrameZero.ApexSeamRepair

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ApexSeamRepair in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign in
theorem solution :
    ∀ (t : PhysicalTile 3 String),
    t ∈ r5InventorySeam.stock ↔
      (t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t =
          seamFork j p :=
  @Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff_proof
end
