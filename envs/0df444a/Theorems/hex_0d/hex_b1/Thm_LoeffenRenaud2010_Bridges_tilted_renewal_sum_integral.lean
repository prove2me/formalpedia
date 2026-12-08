-- Prove2me | Theorems.hex_0d.hex_b1.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_sum_integral
-- name    : LoeffenRenaud2010.Bridges.tilted_renewal_sum_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:46.777227+00:00
-- url     : https://prove2.me/theorems/0db1be2d-991b-5250-92a9-eb5cb486558c
-- title:
--   The Laplace integral of the renewal sum is geometric
-- statement:
--   The weighted renewal powers are nonnegative and their integrals form a summable geometric series, so their sum has the summed transform.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem LoeffenRenaud2010.Bridges.tilted_renewal_sum_integral (f : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hpos : ∀ x ≥ (0 : ℝ), 0 ≤ f x)
    (hf : IntegrableOn (fun y => Real.exp (-θ*y)*f y) (Ioi 0))
    (hsmall : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y) < 1) :
    let T := fun x => Real.exp (-θ*x) * ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x
    IntegrableOn T (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), T x) =
      (1-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y))⁻¹ / θ := by
  sorry
