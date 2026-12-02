-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_root_le_average
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:21.137171+00:00
-- url     : https://prove2.me/submissions/89cb96f0-a454-44b2-a647-924ab52d6eed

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
    canonicalTriangleRadius root left right .root ≤
      (dist root left + dist root right) / 2 := by
  simp only [canonicalTriangleRadius]
  nlinarith [show 0 ≤ dist left right from dist_nonneg]
end Besicovitch
