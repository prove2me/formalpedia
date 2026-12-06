-- Prove2me | solution 2 for Tile.Construction.Select.Select.BF2e.out_side_right_suffix
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:30:38.611874+00:00
-- url     : https://prove2.me/submissions/3cd2e905-6cf3-4a5b-b08c-da835d55e77a

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_2c.hex_1d.Def_Tile_Construction_Select_BF2eInstance
import Definitions.hex_0a.hex_d6.Def_Tile_Construction_Select_BF2eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
set_option autoImplicit false
set_option relaxedAutoImplicit false


set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side_right_suffix_proof :
    ((outCodeOf BF.outCode).drop 256).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (2 : Fin 4) y.1) = some y.2))) = true := by
  decide +kernel

end BF2e

end Select

end Select

end Construction

end Tile

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF2e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    ((outCodeOf BF.outCode).drop 256).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (2 : Fin 4) y.1) = some y.2))) = true :=
  @Tile.Construction.Select.Select.BF2e.out_side_right_suffix_proof
end
