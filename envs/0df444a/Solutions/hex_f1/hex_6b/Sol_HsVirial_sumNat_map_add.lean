-- Prove2me | solution 1 for HsVirial.sumNat_map_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:28.425832+00:00
-- url     : https://prove2.me/submissions/3b3b5e12-66c8-4ca8-a261-5f8fc8264029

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
theorem _root_.solution {X : Type} (xs : List X) (f g : X -> Nat) :
    sumNat (xs.map (fun x => f x + g x)) =
      sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
       simp [sumNat, ih, Nat.add_assoc, Nat.add_left_comm]
end HsVirial
