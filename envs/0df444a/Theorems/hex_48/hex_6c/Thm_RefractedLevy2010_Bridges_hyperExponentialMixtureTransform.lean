-- Prove2me | Theorems.hex_48.hex_6c.Thm_RefractedLevy2010_Bridges_hyperExponentialMixtureTransform
-- name    : RefractedLevy2010.Bridges.hyperExponentialMixtureTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:19.217055+00:00
-- url     : https://prove2.me/theorems/486c60dd-da33-5270-bf62-17e25e66c7ca
-- title:
--   Laplace transform of a hyperexponential mixture on the negative half-line
-- statement:
--   Integrate the finite sum of exponential terms using their exact improper integral.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialMixtureTransform {n : ℕ} (l θ : ℝ) (A α : Fin (n+1) → ℝ)
    (hα : ∀ i, 0 < α i) (hθ : 0 ≤ θ) :
    let f (t : ℝ) := l*∑ i,A i*α i*Real.exp (α i*t)
    IntegrableOn (fun t => f t*Real.exp (θ*t)) (Iio 0) ∧
    (∫ t in Iio (0:ℝ),f t*Real.exp (θ*t)) = l*∑ i,A i*α i/(α i+θ)  := by sorry
