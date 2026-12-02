-- Prove2me | solution 1 for Besicovitch.finiteBallUnion_eq_union_colorBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:01.826293+00:00
-- url     : https://prove2.me/submissions/ec53bba1-1fad-4b67-aa11-d1a584bcbb49

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
attribute [local simp] Besicovitch.finiteBallUnion_nonempty
attribute [local simp] Besicovitch.mem_finiteBallUnion
attribute [local simp] Besicovitch.setEDist_empty_left


attribute [local simp] Besicovitch.mem_colorBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
namespace Besicovitch
theorem _root_.solution (support : Finset SixPointIndex)
    (center : support → X) (radius : support → ℝ) :
    finiteBallUnion support center radius = colorBallUnion support center radius .red ∪
      colorBallUnion support center radius .blue := by
  ext x
  simp only [mem_finiteBallUnion, mem_union, mem_colorBallUnion]
  constructor
  · rintro ⟨i, hi⟩
    cases hcolor : i.1.1
    · exact Or.inl ⟨i, hcolor, hi⟩
    · exact Or.inr ⟨i, hcolor, hi⟩
  · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨i, hi⟩
end Besicovitch
