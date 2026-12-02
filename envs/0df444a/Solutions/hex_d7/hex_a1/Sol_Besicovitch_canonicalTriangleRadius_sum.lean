-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:21.752626+00:00
-- url     : https://prove2.me/submissions/6422c4bb-86e2-4359-816b-953186ea1ab9

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution {X : Type*} [PseudoMetricSpace X]
    (root left right : X) :
    canonicalTriangleRadius root left right .root +
      canonicalTriangleRadius root left right .left +
      canonicalTriangleRadius root left right .right =
      (dist root left + dist root right + dist left right) / 2 := by
  simp only [canonicalTriangleRadius]
  ring
end Besicovitch
