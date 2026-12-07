-- Prove2me | Theorems.hex_08.hex_d6.Thm_Kyprianou_Ch10_LampertiRepair_equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane
-- name    : Kyprianou.Ch10.LampertiRepair.equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:26:35.821386+00:00
-- url     : https://prove2.me/theorems/08d62cee-833a-5043-a3cf-f111dd57a9d5
-- title:
--   Equal real Laplace transforms agree on the negative complex half-plane
-- statement:
--   Integrable negative exponential moments give holomorphic transforms. Analytic uniqueness from the real negative line extends equality to the open half-plane.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Moments.ComplexMGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane (μ ν : Measure ℝ)
    (hμ : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) μ)
    (hν : ∀ t < (0:ℝ), Integrable (fun x : ℝ => Real.exp (t*x)) ν)
    (heq : ∀ t < (0:ℝ), (∫ x, Real.exp (t*x) ∂μ) = ∫ x, Real.exp (t*x) ∂ν) :
    EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re < 0} := by sorry
