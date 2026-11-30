-- Prove2me | solution 1 for HsVirial.sumNat_map_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:28.757136+00:00
-- url     : https://prove2.me/submissions/ba81b5d1-712c-41e5-b93e-a404af3f6f61

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {X : Type} {xs : List X} {f g : X -> Nat}
    (h : forall x, f x = g x) :
    sumNat (xs.map f) = sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [sumNat, h, ih]
end HsVirial
