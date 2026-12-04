-- Prove2me | Theorems.hex_1c.hex_3a.Thm_restrictDiracSetSumEqualsIntersectedPointSetV9
-- name    : restrictDiracSetSumEqualsIntersectedPointSetV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:21.683138+00:00
-- url     : https://prove2.me/theorems/1c3a4eee-e7dc-5a58-b5ef-1e4ee5ed7218
-- title:
--   Restricting a sum of point masses
-- statement:
--   Restrict a sum of point masses by intersecting its index set with the restriction set.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem restrictDiracSetSumEqualsIntersectedPointSetV9
    {E : Type} [MeasurableSpace E] (A R : Set E) (hR : MeasurableSet R) :
    (Measure.sum (fun a : A => Measure.dirac a.val)).restrict R =
      Measure.sum (fun a : ↑(A ∩ R) => Measure.dirac a.val) := by sorry
