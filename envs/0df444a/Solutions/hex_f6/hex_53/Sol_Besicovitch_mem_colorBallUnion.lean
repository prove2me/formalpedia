-- Prove2me | solution 1 for Besicovitch.mem_colorBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:33.637212+00:00
-- url     : https://prove2.me/submissions/762c4749-4995-4c1a-86a3-6b3346cb3873

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset SixPointIndex}
    {center : support → X}
    {radius : support → ℝ} {color : SixPointColor} {x : X} :
    x ∈ colorBallUnion support center radius color ↔
      ∃ i : support, i.1.1 = color ∧ x ∈ Metric.ball (center i) (radius i) := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, hcolor, hi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hcolor⟩, hi⟩
end Besicovitch
