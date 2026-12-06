-- Prove2me | Theorems.hex_0e.hex_94.Thm_Kyprianou_Ch09_McKean_gatedProductRemoveRestrict
-- name    : Kyprianou.Ch09.McKean.gatedProductRemoveRestrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:58:32.235307+00:00
-- url     : https://prove2.me/theorems/0e940b75-495b-5361-b455-df9f11fccef1
-- title:
--   Removing a finite-stop restriction from a gated product integral
-- statement:
--   A product integral whose integrand vanishes outside finite stops is unchanged if the underlying stop-coordinate measure is restricted to finite stops.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A nonnegative test integrated on finite stops with strict residual
survival is the same test integrated on the original product with its
actual extended-time survival indicator. -/

theorem Kyprianou.Ch09.McKean.gatedProductRemoveRestrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (M : Measure (WithTop ℝ≥0)) [SFinite M]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (G : Ω × WithTop ℝ≥0 → ℝ≥0∞) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    (∫⁻ p, B.indicator G p ∂(P'.prod M)) =
      ∫⁻ p, C.indicator G p ∂(P.prod M) := by sorry
