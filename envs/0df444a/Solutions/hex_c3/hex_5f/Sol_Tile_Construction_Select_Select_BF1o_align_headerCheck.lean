-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1o.align_headerCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:36:45.987703+00:00
-- url     : https://prove2.me/submissions/fe9a50c8-d2d2-46c6-a12f-e0fe0a9bcc57

import Definitions.hex_21.hex_bd.Def_Tile_Construction_Select_BF1oGenerated_grp
import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1o.keyTable = BF0o.keyTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF1oInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

private def diffStates : List ℕ := BFDiffStates.oddSides

/-- **The BF1o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1o.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1o.keyALIGN, BF1o.keyFUP, BF1o.keyPACE, BF1o.keyBterm] from rfl)

theorem align_headerCheck_proof : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true :=
  tables_agree.headerScanCheckB (by decide) BF.align_headerCheck

end Tile.Construction.Select.Select.BF1o



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1o in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true :=
  @Tile.Construction.Select.Select.BF1o.align_headerCheck_proof
end
