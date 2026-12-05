-- Prove2me | Theorems.hex_31.hex_50.Thm_Kyprianou_Ch08_StageB_deterministicGouBVUpperEnvelopeV1
-- name    : Kyprianou.Ch08.StageB.deterministicGouBVUpperEnvelopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:09.507977+00:00
-- url     : https://prove2.me/theorems/31509801-25d8-49ca-9d74-2b73fb164c09
-- title:
--   OU upper bound for bounded upward drift
-- statement:
--   The stated deterministic analytic bound and its consequences.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in

theorem Kyprianou.Ch08.StageB.deterministicGouBVUpperEnvelopeV1 (f : ℝ → ℝ) (r d y t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (hf0 : f 0 = 0)
    (hfup : ∀ s u : ℝ, 0 ≤ s → s ≤ u → f u - f s ≤ d*(u-s))
    (hI : IntervalIntegrable (fun s => r*Real.exp (r*s)*f s) volume 0 t) :
    Real.exp (-r*t) *
      (y + (Real.exp (r*t)*f t - ∫ s in (0 : ℝ)..t, r*Real.exp (r*s)*f s)) ≤
      Real.exp (-r*t)*y + (d/r)*(1-Real.exp (-r*t)) := by sorry
