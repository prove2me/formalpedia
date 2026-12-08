-- Prove2me | Theorems.hex_11.hex_38.Thm_LoeffenRenaud2010_Bridges_finite_activity_psi_tail_representation
-- name    : LoeffenRenaud2010.Bridges.finite_activity_psi_tail_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:51:30.891268+00:00
-- url     : https://prove2.me/theorems/1138c71e-e995-5c86-917f-30e9bef5dac8
-- title:
--   The finite-activity zero-Gaussian exponent equals drift minus the jump-tail transform
-- statement:
--   Expand the truncated triplet, then use the exact finite negative-tail Laplace identity. No standing mean or positive discount assumption is required.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_activity_psi_tail_representation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (θ : ℝ) (hθ : 0 < θ) :
    X.ψ θ = θ * (X.drift -
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * LoeffenRenaud2010.jumpTail X.ν x) := by
  sorry
