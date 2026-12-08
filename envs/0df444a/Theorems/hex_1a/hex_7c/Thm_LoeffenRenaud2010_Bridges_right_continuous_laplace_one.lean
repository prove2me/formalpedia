-- Prove2me | Theorems.hex_1a.hex_7c.Thm_LoeffenRenaud2010_Bridges_right_continuous_laplace_one
-- name    : LoeffenRenaud2010.Bridges.right_continuous_laplace_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:28:23.213411+00:00
-- url     : https://prove2.me/theorems/1a7c2b17-a1b4-5ffb-ad90-09f08a4c7315
-- title:
--   A right-continuous function with the transform of one is one
-- statement:
--   Subtract the constant one, apply signed Laplace uniqueness almost everywhere, and upgrade using one-sided continuity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_continuous_laplace_one (R : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hR : ∀ x > 0, ContinuousWithinAt R (Ici x) x)
    (hLap : ∀ θ > b,
      IntegrableOn (fun x => Real.exp (-(θ*x))*R x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*R x)=1/θ) :
    ∀ x > 0, R x = 1 := by
  sorry
