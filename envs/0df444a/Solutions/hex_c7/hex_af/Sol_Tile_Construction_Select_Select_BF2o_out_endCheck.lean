-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF2o.out_endCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:20:59.155446+00:00
-- url     : https://prove2.me/submissions/1747165d-4045-46c5-aa1c-4b3509ac3437

import Theorems.hex_96.hex_dc.Thm_Tile_Construction_Select_Select_BF2e_out_endCheck
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF2oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF2o machine table is the `BF2e` machine table.** -/
theorem tables_agree_e : Data.TablesAgree [] BF2e.data data :=
  Data.TablesAgree.of_eq
    (show BF2e.optTable = BF2o.optTable by simp only [BF2e.optTable, BF2o.optTable])
    (show BF2e.keyTable = BF2o.keyTable by simp only [BF2e.keyTable, BF2o.keyTable])
    (show [BF2e.keyALIGN, BF2e.keyFUP, BF2e.keyPACE, BF2e.keyBterm] =
      [BF2o.keyALIGN, BF2o.keyFUP, BF2o.keyPACE, BF2o.keyBterm] from rfl)

theorem out_endCheck_proof :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  tables_agree_e.endScanCheckB (Data.all_out_nil _) BF2e.out_endCheck

end Tile.Construction.Select.Select.BF2o



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF2o in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  @Tile.Construction.Select.Select.BF2o.out_endCheck_proof
end
