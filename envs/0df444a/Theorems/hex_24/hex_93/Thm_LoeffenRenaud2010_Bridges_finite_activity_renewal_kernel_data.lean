-- Prove2me | Theorems.hex_24.hex_93.Thm_LoeffenRenaud2010_Bridges_finite_activity_renewal_kernel_data
-- name    : LoeffenRenaud2010.Bridges.finite_activity_renewal_kernel_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:27:59.297596+00:00
-- url     : https://prove2.me/theorems/2493791b-93f2-5eef-bfee-f495cf662b85
-- title:
--   The finite-activity renewal kernel meets the renewal theorem hypotheses
-- statement:
--   A finite log-convex negative jump tail yields a bounded log-convex kernel with measurable zero extension and integrable exponential tilts.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_43.hex_a3.Thm_LoeffenRenaud2010_Bridges_log_convex_renewal_kernel
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_activity_renewal_kernel_data (ν : Measure ℝ) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 < c)
    (hν : ν (Iio (0 : ℝ)) < ⊤)
    (ht : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    let f := fun x => (q + LoeffenRenaud2010.jumpTail ν x) / c
    LoeffenRenaud2010.LogConvex f ∧
    Measurable (fun x : ℝ => if 0 < x then f x else 0) ∧
    (∃ M, ∀ x > (0 : ℝ), f x ≤ M) ∧
    (∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)) := by
  sorry
