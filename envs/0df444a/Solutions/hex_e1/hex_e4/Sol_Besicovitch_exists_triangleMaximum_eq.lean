-- Prove2me | solution 1 for Besicovitch.exists_triangleMaximum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:15.041729+00:00
-- url     : https://prove2.me/submissions/eabdf314-3bca-4dff-bb69-1617401be320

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
theorem _root_.solution (value : SixPointLabel → ℝ) :
    ∃ label, triangleMaximum value = value label := by
  rcases max_choice (value .root) (max (value .left) (value .right)) with h | h
  · exact ⟨.root, h⟩
  · rcases max_choice (value .left) (value .right) with h' | h'
    · exact ⟨.left, h.trans h'⟩
    · exact ⟨.right, h.trans h'⟩
end Besicovitch
