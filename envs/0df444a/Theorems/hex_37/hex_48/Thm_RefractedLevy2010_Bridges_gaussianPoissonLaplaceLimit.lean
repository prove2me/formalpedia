-- Prove2me | Theorems.hex_37.hex_48.Thm_RefractedLevy2010_Bridges_gaussianPoissonLaplaceLimit
-- name    : RefractedLevy2010.Bridges.gaussianPoissonLaplaceLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:25.80459+00:00
-- url     : https://prove2.me/theorems/374838c4-41dd-526f-a347-90b80b0e6d9c
-- title:
--   Exact Gaussian limit of the compensated negative Poisson Laplace exponent
-- statement:
--   Exact Gaussian limit of the compensated negative Poisson Laplace exponent.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Filter Asymptotics
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianPoissonLaplaceLimit (σ θ : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*
      (Real.exp (-σ*θ/((n:ℝ)+1))-1+σ*θ/((n:ℝ)+1))) atTop (𝓝 (σ^2*θ^2/2))  := by sorry
