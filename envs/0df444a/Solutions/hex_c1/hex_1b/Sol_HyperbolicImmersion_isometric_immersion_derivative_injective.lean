-- Prove2me | solution 1 for HyperbolicImmersion.isometric_immersion_derivative_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:01:06.180351+00:00
-- url     : https://prove2.me/submissions/3baa55cd-6040-401c-9807-5281e3861c0c

import Mathlib
import Definitions.hex_e2.hex_e9.Def_HyperbolicImmersion_Defs
open HyperbolicImmersion
open scoped ContDiff
theorem solution (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4))
    (hf : IsSmoothIsometricImmersion f) (p : ℝ × ℝ) (hp : p ∈ upperHalfPlane) :
    Function.Injective (fderiv ℝ f p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := hf.2 p hp v
  rw [hv, norm_zero] at h
  have hp2 : (0:ℝ) < p.2 := hp
  have hq : p.2 ^ 2 ≠ 0 := by positivity
  have h0 : v.1 ^ 2 + v.2 ^ 2 = 0 := by
    have h' : (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 = 0 := by rw [← h]; norm_num
    exact (div_eq_zero_iff.mp h').resolve_right hq
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h1 h2

