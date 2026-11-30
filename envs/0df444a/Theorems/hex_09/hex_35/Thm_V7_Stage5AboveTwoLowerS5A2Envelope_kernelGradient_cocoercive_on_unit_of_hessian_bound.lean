-- Prove2me | Theorems.hex_09.hex_35.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelGradient_cocoercive_on_unit_of_hessian_bound
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.kernelGradient_cocoercive_on_unit_of_hessian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:36.84855+00:00
-- url     : https://prove2.me/theorems/09351e21-642c-4d59-88c9-935ed5be8b1c
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: kernel Gradient cocoercive on unit of hessian bound
-- statement:
--   Exact unit-ball cocoercivity of the concrete kernel gradient, derived
--   from the genuine Hessian, its PSD Cauchy--Schwarz inequality, and the frozen
--   quadratic Hessian bound.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelCocoercivity.lean#L51-L175
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelCocoercivity.lean#L51-L175

import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
set_option autoImplicit true
open scoped Interval
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.kernelGradient_cocoercive_on_unit_of_hessian_bound
    {p r theta M : ℝ}
    (hp : 1 < p) (hr : 2 < r) (htheta : 1 < theta)
    (htr : 2 * theta < r) (hM : 0 ≤ M) {d : ℕ}
    (hbound : ∀ z e : Point d, lpNorm p z ≤ 1 →
      O3.pairing e (kernelHessian r theta z e) ≤
        M * lpNorm p e ^ (2 : ℕ)) :
    KernelCocoerciveOnUnit p M (kernelGradientVector (d := d) r theta) := by sorry
