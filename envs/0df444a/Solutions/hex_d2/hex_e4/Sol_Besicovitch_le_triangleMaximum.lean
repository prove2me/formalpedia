-- Prove2me | solution 1 for Besicovitch.le_triangleMaximum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:09.828721+00:00
-- url     : https://prove2.me/submissions/6fb77dab-b026-42d7-a5b2-365da9fe8404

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
theorem _root_.solution (value : SixPointLabel → ℝ) (label : SixPointLabel) :
    value label ≤ triangleMaximum value := by
  cases label <;> simp [triangleMaximum]
end Besicovitch
