-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_left_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:55.787154+00:00
-- url     : https://prove2.me/submissions/99e1daf8-e15b-49d4-af14-dc724a7a25f1

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution (root left right : X) :
    canonicalTriangleRadius root left right .left +
      canonicalTriangleRadius root left right .right = dist left right := by
  simp only [canonicalTriangleRadius]
  ring
end Besicovitch
