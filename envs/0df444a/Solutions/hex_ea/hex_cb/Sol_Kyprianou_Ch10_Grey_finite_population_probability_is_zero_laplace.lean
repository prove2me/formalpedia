-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_population_probability_is_zero_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:50:51.126381+00:00
-- url     : https://prove2.me/submissions/725b32b0-9aa4-4522-af08-1538fb0a98f4

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (t x : Time) :
    laplace Y x t 0 = Y.law x {w | Y.process t w ≠ ⊤} := by
  unfold laplace
  have hF : (fun w => expNegMass 0 (Y.process t w)) =
      {w | Y.process t w ≠ ⊤}.indicator (1 : Ω → Mass) := by
    funext w
    by_cases hw : Y.process t w = ⊤ <;> simp [expNegMass,hw]
  have hSet : MeasurableSet {w | Y.process t w ≠ ⊤} :=
    (Y.measurable_coordinate t (measurableSet_singleton ⊤)).compl
  rw [hF, lintegral_indicator_one hSet]
