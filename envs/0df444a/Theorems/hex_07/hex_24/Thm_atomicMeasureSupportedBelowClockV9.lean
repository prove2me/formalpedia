-- Prove2me | Theorems.hex_07.hex_24.Thm_atomicMeasureSupportedBelowClockV9
-- name    : atomicMeasureSupportedBelowClockV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:11:31.961907+00:00
-- url     : https://prove2.me/theorems/072490a3-7a12-5a72-8216-a71adc07695d
-- title:
--   An atomic measure supported below a lifetime is already stopped
-- statement:
--   Restricting an atomic measure to the points strictly before the lifetime preserves it when all atoms are before that lifetime.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem atomicMeasureSupportedBelowClockV9 {E : Type} [MeasurableSpace E]
    (N : Measure (NNReal × E)) (A : Set (NNReal × E)) (L : WithTop NNReal)
    (h : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (hs : ∀ a ∈ A, (a.1 : WithTop NNReal) < L) :
    N.restrict {a | (a.1 : WithTop NNReal) < L} = N := by sorry
