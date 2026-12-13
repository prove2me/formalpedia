-- Prove2me | Theorems.hex_18.hex_02.Thm_RefractedLevy2010_Bridges_positivePrimitiveLaplaceDerivative
-- name    : RefractedLevy2010.Bridges.positivePrimitiveLaplaceDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:06:59.037515+00:00
-- url     : https://prove2.me/theorems/1802b937-27dd-539b-af02-eff144296486
-- title:
--   Laplace transform of a nonnegative primitive density
-- statement:
--   Truncate the derivative at finite horizons, bound its weighted mass by the integrable primitive, and remove truncation before applying the cumulative Laplace identity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.positivePrimitiveLaplaceDerivative (g H : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hg : ∀ t, 0 ≤ g t)
    (hG : ∀ t : ℝ, 0 ≤ t → IntegrableOn g (Ioc 0 t) ∧
      (∫ s in Ioc (0 : ℝ) t, g s) = H t)
    (hH : IntegrableOn (fun t => Real.exp (-(θ*t)) * H t) (Ioi 0)) :
    IntegrableOn (fun s => Real.exp (-(θ*s)) * g s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s)) * g s) =
      θ * (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t)) * H t)  := by sorry
