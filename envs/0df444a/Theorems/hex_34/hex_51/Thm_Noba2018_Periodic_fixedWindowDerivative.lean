-- Prove2me | Theorems.hex_34.hex_51.Thm_Noba2018_Periodic_fixedWindowDerivative
-- name    : Noba2018.Periodic.fixedWindowDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:39.244733+00:00
-- url     : https://prove2.me/theorems/34515aeb-dde2-59f5-a073-9c2203ba1503
-- title:
--   fixed Window Derivative
-- statement:
--   fixed Window Derivative for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Differentiate a fixed positive interval in the outer variable. The
shifted scale argument is uniformly away from its potentially singular
origin as long as x>b. -/

theorem Noba2018.Periodic.fixedWindowDerivative (V V' W : ℝ → ℝ) (b x : ℝ) (hb : 0 ≤ b) (hbx : b < x)
    (hV : Measurable V) (hV' : Measurable V') (hW : Measurable W)
    (hVc : ContinuousOn V (Ioi 0)) (hV'c : ContinuousOn V' (Ioi 0))
    (hD : ∀ s > 0, HasDerivAt V (V' s) s) (hWI : IntervalIntegrable W volume 0 b) :
    HasDerivAt (fun y => ∫ u in (0 : ℝ)..b, V (y-u)*W u)
      (∫ u in (0 : ℝ)..b, V' (x-u)*W u) x := by sorry
