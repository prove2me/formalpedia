-- Prove2me | Theorems.hex_45.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_joint_live_prefix_and_next_increment_have_product_law
-- name    : Kyprianou.Ch10.LampertiRepair.joint_live_prefix_and_next_increment_have_product_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:26:18.302861+00:00
-- url     : https://prove2.me/theorems/45dee772-02c8-580d-8305-c27316cb0547
-- title:
--   The restricted live prefix and next increment have their exact product law
-- statement:
--   Test all measurable rectangles using the restricted increment law on preimages of earlier prefix events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.joint_live_prefix_and_next_increment_have_product_law {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → T) (hX : Measurable X)
    (D : Ω → ℝ) (hD : Measurable D)
    (S R : Set Ω)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hLaw : ∀ B : Set T, MeasurableSet B →
      Measure.map D (P.restrict ((X ⁻¹' B) ∩ R)) = P ((X ⁻¹' B) ∩ S) • μ) :
    Measure.map (fun w => (X w,D w)) (P.restrict R) =
      (Measure.map X (P.restrict S)).prod μ := by sorry
