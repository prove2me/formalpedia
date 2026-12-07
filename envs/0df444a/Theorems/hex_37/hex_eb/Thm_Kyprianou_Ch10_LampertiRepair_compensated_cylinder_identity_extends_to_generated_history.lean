-- Prove2me | Theorems.hex_37.hex_eb.Thm_Kyprianou_Ch10_LampertiRepair_compensated_cylinder_identity_extends_to_generated_history
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_cylinder_identity_extends_to_generated_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:21:28.767391+00:00
-- url     : https://prove2.me/theorems/37ebbe63-1932-5bc5-a122-1c96bce13b1e
-- title:
--   The compensated identity on finite cylinders extends to the whole observable history
-- statement:
--   Apply the Dynkin system argument to preimages of square cylinders. Integrability permits complements and countable disjoint unions.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory MeasurableSpace Set Function
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_cylinder_identity_extends_to_generated_history {Ω I S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → I → S) (hX : Measurable X)
    (F G : Ω → ℝ) (hF : Integrable F P) (hG : Integrable G P)
    (hTest : ∀ (T : Finset I) (B : I → Set S), (∀ i, MeasurableSet (B i)) →
      (∫ w in X ⁻¹' ((T : Set I).pi B), F w ∂P) =
        ∫ w in X ⁻¹' ((T : Set I).pi B), G w ∂P)
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap X MeasurableSpace.pi] A) :
    (∫ w in A, F w ∂P) = ∫ w in A, G w ∂P := by sorry
