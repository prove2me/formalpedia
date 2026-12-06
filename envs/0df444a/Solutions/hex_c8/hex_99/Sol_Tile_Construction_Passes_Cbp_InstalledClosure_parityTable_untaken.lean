-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.InstalledClosure.parityTable_untaken
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:25:27.211934+00:00
-- url     : https://prove2.me/submissions/95d8e37f-14f2-40f5-ba9a-95fd0dc9f478

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Cbp.InstalledClosure
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

theorem parityTable_untaken_proof (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (phFin,sig untaken) = some 1173 := by
  fin_cases side <;> cases odd <;> decide +kernel

end Tile.Construction.Passes.Cbp.InstalledClosure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.InstalledClosure in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Encoding.SelectionAutomaton (Act) in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Passes.Cbp.Residue in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool),
    lookupCode (parityTable side odd).selCode (phFin,sig untaken) = some 1173 :=
  @Tile.Construction.Passes.Cbp.InstalledClosure.parityTable_untaken_proof
end
