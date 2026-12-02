-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:17.761904+00:00
-- url     : https://prove2.me/submissions/85b12b71-780c-40d6-9ce1-09ce98d00f8d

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
theorem _root_.solution (root left right : X) (label : SixPointLabel) :
    0 ≤ canonicalTriangleRadius root left right label := by
  cases label
  · simp only [canonicalTriangleRadius]
    have htriangle := dist_triangle left root right
    rw [dist_comm left root] at htriangle
    nlinarith
  · simp only [canonicalTriangleRadius]
    nlinarith [dist_triangle root left right]
  · simp only [canonicalTriangleRadius]
    have htriangle := dist_triangle root right left
    rw [dist_comm right left] at htriangle
    nlinarith
end Besicovitch
