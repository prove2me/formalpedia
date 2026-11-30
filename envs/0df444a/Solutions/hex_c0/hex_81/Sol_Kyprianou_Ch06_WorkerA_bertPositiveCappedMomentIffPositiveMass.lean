-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPositiveCappedMomentIffPositiveMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:12:30.165666+00:00
-- url     : https://prove2.me/submissions/8aa8734c-7487-4ce0-b9d8-f39661a025f8

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Every strictly positive cap has positive capped moment exactly when positive mass is nonzero. -/
theorem solution (mu : Measure Real) (x : Real) (hx : 0 < x) :
    0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu) ↔
    0 < mu (Ioi (0 : Real)) := by
  constructor
  · intro h
    by_contra! hm
    have hz : mu (Ioi (0 : Real)) = 0 := le_antisymm hm bot_le
    rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure] at h
    exact (lt_irrefl _ h)
  · intro hm
    by_contra! h
    have hz : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu) = 0 :=
      le_antisymm h bot_le
    have hAE := (lintegral_eq_zero_iff (by fun_prop : Measurable
      (fun u : Real => ENNReal.ofReal (min x u)))).mp hz
    have hfalse : ∀ᵐ u ∂mu.restrict (Ioi (0 : Real)), False := by
      filter_upwards [hAE,ae_restrict_mem measurableSet_Ioi] with u hu hu'
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (lt_min hx hu'))) hu
    have hz' : mu (Ioi (0 : Real)) = 0 := by
      rw [ae_iff] at hfalse
      simpa only [not_false_eq_true,Set.setOf_true,Measure.restrict_apply_univ] using hfalse
    exact (ne_of_gt hm) hz'
