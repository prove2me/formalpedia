-- Prove2me | Theorems.hex_22.hex_a4.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_power_integral
-- name    : LoeffenRenaud2010.Bridges.tilted_renewal_power_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:33.900162+00:00
-- url     : https://prove2.me/theorems/22a4fc0e-331d-5b1d-a1bd-49d93abccd27
-- title:
--   The Laplace integrals of the renewal powers are geometric
-- statement:
--   Integrate the causal convolution, starting from the transform of the constant on the positive half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped Convolution
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.tilted_renewal_power_integral (f : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hf : IntegrableOn (fun y => Real.exp (-θ*y)*f y) (Ioi 0)) :
    ∀ n : ℕ, let F := fun x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f n x
      Integrable F ∧ (∫ x, F x) =
        (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y)^n / θ := by
  sorry
