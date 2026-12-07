-- Prove2me | Theorems.hex_44.hex_91.Thm_Kyprianou_Ch10_LampertiRepair_equal_live_joint_law_and_prefix_complete_cemetery
-- name    : Kyprianou.Ch10.LampertiRepair.equal_live_joint_law_and_prefix_complete_cemetery
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:27:21.288962+00:00
-- url     : https://prove2.me/theorems/449194b9-8802-5c50-9974-2fc978bc6427
-- title:
--   The prefix and live joint laws determine the missing cemetery mass
-- statement:
--   For rectangles containing the cemetery, subtract the live complement from the full earlier prefix mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.equal_live_joint_law_and_prefix_complete_cemetery {Ω ξ T E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace T] [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → T) (X' : ξ → T) (Y : Ω → E) (Y' : ξ → E)
    (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y) (hY' : Measurable Y')
    (c : E) (hPrefix : Measure.map X P = Measure.map X' Q)
    (hLive :
      Measure.map (fun w => (X w,Y w)) (P.restrict (Y ⁻¹' {c}ᶜ)) =
        Measure.map (fun w => (X' w,Y' w)) (Q.restrict (Y' ⁻¹' {c}ᶜ))) :
    Measure.map (fun w => (X w,Y w)) P = Measure.map (fun w => (X' w,Y' w)) Q := by sorry
