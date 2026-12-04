-- Prove2me | Theorems.hex_38.hex_11.Thm_jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
-- name    : jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:22:20.744869+00:00
-- url     : https://prove2.me/theorems/38118f55-82d2-58a1-96e8-53ded7ef3471
-- title:
--   Joint stopped-state laws agree if their increasing prefix approximations agree
-- statement:
--   If two joint laws agree at every measurable prefix approximation and each measure evaluation increases to its full value almost surely, their joint full random-measure laws agree.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
    {Ω Ω' Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → Z) (Y : Ω' → Z) (hX : Measurable X) (hY : Measurable Y)
    (N : Ω → Measure E) (M : Ω' → Measure E) (hN : Measurable N) (hM : Measurable M)
    (Nn : Nat → Ω → Measure E) (Mn : Nat → Ω' → Measure E)
    (hNn : ∀ n, Measurable (Nn n)) (hMn : ∀ n, Measurable (Mn n))
    (hL : ∀ n, Measure.map (fun w => (X w,Nn n w)) P =
      Measure.map (fun w => (Y w,Mn n w)) Q)
    (hMonoN : ∀ w A, MeasurableSet A → Monotone (fun n => Nn n w A))
    (hMonoM : ∀ w A, MeasurableSet A → Monotone (fun n => Mn n w A))
    (hSupN : ∀ᵐ w ∂P, ∀ A, MeasurableSet A → N w A = ⨆ n, Nn n w A)
    (hSupM : ∀ᵐ w ∂Q, ∀ A, MeasurableSet A → M w A = ⨆ n, Mn n w A) :
    Measure.map (fun w => (X w,N w)) P = Measure.map (fun w => (Y w,M w)) Q := by sorry
