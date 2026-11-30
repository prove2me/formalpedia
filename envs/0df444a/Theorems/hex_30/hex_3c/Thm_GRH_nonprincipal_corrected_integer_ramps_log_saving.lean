-- Prove2me | Theorems.hex_30.hex_3c.Thm_GRH_nonprincipal_corrected_integer_ramps_log_saving
-- name    : GRH.nonprincipal_corrected_integer_ramps_log_saving
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:11:21.427543+00:00
-- url     : https://prove2.me/theorems/303c9ee0-b44e-519c-8520-e581361703be
-- title:
--   One logarithm of saving in the two corrected integer ramps for every nonprincipal character
-- statement:
--   For each fixed nonprincipal Dirichlet character, both the von Mangoldt ramp and the corrected ordinary-prime ramp have absolute value at most C times k/(1+log k), at every sufficiently large integer k. The constant may depend on the character.
-- source:
--   Quantitative unconditional estimate for the existing integer ramp-window target https://prove2.me/theorems/bcdc1c37-1d9b-4169-9472-b95a87c49451 and prime-only target https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_corrected_integer_ramps_log_saving (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      let b := fun n : ℕ => (χ (n:ZMod q)).re
      let c := (deriv χ.LFunction 1 / χ.LFunction 1).re
      let F := (∑ n ∈ range (k+1), vonMangoldt n*b n * max ((k:ℝ)/n-1) 0) + (k:ℝ)*c
      let P := (∑ n ∈ range (k+1) with n.Prime, Real.log n*b n * max ((k:ℝ)/n-1) 0) +
        (k:ℝ)*(c + ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*b n/n)
      |F| * (1+Real.log k) ≤ C*(k:ℝ) ∧ |P| * (1+Real.log k) ≤ C*(k:ℝ) := by sorry
