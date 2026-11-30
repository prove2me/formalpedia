-- Prove2me | Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
-- name    : Kyprianou.Ch05.bivariateTruncatedProjectionIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:47:37.677735+00:00
-- url     : https://prove2.me/theorems/46a66bf6-2df1-5b73-94ed-5fe60c3a9dd8
-- title:
--   bivariateTruncatedProjectionIntegrableV1
-- statement:
--   The two nonnegative coordinate weights and any nonnegative linear combination
--   are integrable after truncation at one under the bivariate Levy condition.
-- source:
--   Kyprianou (2006), Exercise 5.4, projected Levy measure

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateTruncatedProjectionIntegrableV1
    (Pi : Measure (ℝ × ℝ))
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |a*z.1+b*z.2|) Pi := by sorry
