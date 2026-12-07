-- Prove2me | solution 2 for HsVirial.list_map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:44.734795+00:00
-- url     : https://prove2.me/submissions/2e5774fb-7a4d-48c5-8bca-036f343e7df0

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial
theorem solution {X Y Z : Type} (xs : List X) (f : X -> Y)
    (g : Y -> Z) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
