-- Prove2me | Theorems.hex_40.hex_48.Thm_DeGiorgi_HasWeakPartialDeriv_mul_smooth
-- name    : DeGiorgi.HasWeakPartialDeriv.mul_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:36:23.704546+00:00
-- url     : https://prove2.me/theorems/4048a692-788f-58ac-809b-6104a9b6042e
-- title:
--   Has Weak Partial Deriv: mul smooth
-- statement:
--   Product rule for weak derivatives against a smooth scalar factor.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/WeakDerivatives.lean#L139-L207
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/WeakDerivatives.lean#L139-L207

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.HasWeakPartialDeriv.mul_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    HasWeakPartialDeriv i
      (fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by sorry
