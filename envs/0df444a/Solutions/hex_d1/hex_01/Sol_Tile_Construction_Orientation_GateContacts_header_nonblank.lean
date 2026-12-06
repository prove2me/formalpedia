-- Prove2me | solution 1 for Tile.Construction.Orientation.GateContacts.header_nonblank
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:04:04.927802+00:00
-- url     : https://prove2.me/submissions/4a9a1c3e-fd82-4638-be46-9ab734fa646c

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_a2.hex_c8.Thm_Tile_Construction_Family_GateClosed_owning_cbp_fibre

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Orientation.GateContacts
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem totalFrame_eq_add (side outer : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer = side + outer := rfl

/-- Parameterized change of origin for the existing four-side theorem. -/
theorem shifted_frame (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.totalFrame (turn + 2) 2 = turn := by
  have htwo : (2 : Fin 4) + 2 = 0 := rfl
  rw [totalFrame_eq_add, add_assoc, htwo, add_zero]

theorem shifted_turn (turn : Fin 4) : (2 : Fin 4) + (turn + 2) = turn := by
  calc
    (2 : Fin 4) + (turn + 2) = turn + ((2 : Fin 4) + 2) := by ac_rfl
    _ = turn := by
      rw [show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

/-- Closed owning-source theorem; no global stock computation is introduced. -/
theorem owning_fibre (turn : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily (Tile.Construction.Seed.MacroSeedLane.sideIdx
        turn)).fibre zm
      (some (launchLabel turn)) = {header turn} := by
  have h := Tile.Construction.Family.GateClosed.owning_cbp_fibre (turn + 2)
  -- Keep the complete dependent header projection behind a single function.
  change (Tile.Construction.Family.Select.physicalFamily
      (Tile.Construction.Seed.MacroSeedLane.sideIdx ((2 : Fin 4) + (turn + 2)))).fibre zm
    (some (launchLabel (Tile.Construction.Frames.FrozenBgateSides.totalFrame (turn + 2) 2))) =
      {header ((2 : Fin 4) + (turn + 2))} at h
  rw [shifted_frame turn, shifted_turn turn] at h
  exact h

theorem header_input (turn : Fin 4) :
    header turn zm = some (launchLabel turn) := by
  have hm : header turn ∈
      (Tile.Construction.Family.Select.physicalFamily (Tile.Construction.Seed.MacroSeedLane.sideIdx
          turn)).fibre zm
        (some (launchLabel turn)) := by
    rw [owning_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Family.mem_fibre.mp hm).2

theorem header_nonblank_proof (turn : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (header turn) = true :=
  nonblank_of_face _ zm _ (header_input turn)

end Tile.Construction.Orientation.GateContacts



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.GateContacts in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Delay.DepositRepairInternal in
open Tile.Construction.Orientation.Projection in
theorem solution :
    ∀ (turn : Fin 4),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (header turn) = true :=
  @Tile.Construction.Orientation.GateContacts.header_nonblank_proof
end
