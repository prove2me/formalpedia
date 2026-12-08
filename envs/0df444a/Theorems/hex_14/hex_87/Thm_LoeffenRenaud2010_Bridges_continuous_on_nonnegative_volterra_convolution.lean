-- Prove2me | Theorems.hex_14.hex_87.Thm_LoeffenRenaud2010_Bridges_continuous_on_nonnegative_volterra_convolution
-- name    : LoeffenRenaud2010.Bridges.continuous_on_nonnegative_volterra_convolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:52.56899+00:00
-- url     : https://prove2.me/theorems/14876d96-e997-5e4a-9635-8ee7e5132ef7
-- title:
--   One-sided convolution of continuous kernels is continuous
-- statement:
--   Rescale to a fixed unit interval, extend the kernels continuously by constant values to the negative half-line, and use continuity of a compact-interval parameter integral.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.continuous_on_nonnegative_volterra_convolution (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x : ℝ => ∫ y in (0 : ℝ)..x, f (x-y) * g y) (Ici 0) := by
  sorry
