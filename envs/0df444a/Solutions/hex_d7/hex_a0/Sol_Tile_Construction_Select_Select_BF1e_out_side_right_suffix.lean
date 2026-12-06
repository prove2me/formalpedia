-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1e.out_side_right_suffix
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-24T23:12:41.140803+00:00
-- url     : https://prove2.me/submissions/9ca8b7cb-d560-4537-ab36-4b75fe3fec29

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_54.hex_6e.Def_Tile_Construction_Select_BF1eInstance
import Definitions.hex_4f.hex_6d.Def_Tile_Construction_Select_BF1eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
set_option autoImplicit false
set_option relaxedAutoImplicit false


set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side_right_suffix_proof :
    ((outCodeOf BF.outCode).drop 256).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (1 : Fin 4) y.1) = some y.2))) = true := by
  decide +kernel

end BF1e

end Select

end Select

end Construction

end Tile

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    ((outCodeOf BF.outCode).drop 256).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (1 : Fin 4) y.1) = some y.2))) = true :=
  @Tile.Construction.Select.Select.BF1e.out_side_right_suffix_proof
end
