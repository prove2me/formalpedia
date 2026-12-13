-- Prove2me | Theorems.hex_24.hex_b2.Thm_RefractedLevy2010_Bridges_exponentialScaleDerivative
-- name    : RefractedLevy2010.Bridges.exponentialScaleDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:37.901607+00:00
-- url     : https://prove2.me/theorems/24b2b767-33f5-5761-a0b2-15796e75a3c4
-- title:
--   Differentiate a finite scale sum on the positive half-line
-- statement:
--   Differentiate a finite scale sum on the positive half-line.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.exponentialScaleDerivative {ι : Type*} [Fintype ι] (D θ : ι → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0:ℝ), W t = ∑ i,D i*Real.exp (θ i*t)) (t : ℝ) (ht : 0 < t) :
    deriv W t = ∑ i,D i*θ i*Real.exp (θ i*t)  := by sorry
