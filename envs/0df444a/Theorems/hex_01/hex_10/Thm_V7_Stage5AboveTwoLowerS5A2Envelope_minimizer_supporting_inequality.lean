-- Prove2me | Theorems.hex_01.hex_10.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_supporting_inequality
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_supporting_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:23:17.436963+00:00
-- url     : https://prove2.me/theorems/0110c7ca-989b-4e4b-9647-31c3198de329
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: minimizer supporting inequality
-- statement:
--   The first-order relation at an infimal minimizer, proved directly from
--   minimality, convexity of the nonsmooth objective, and the genuine derivative
--   of the kernel.  No subgradient oracle for `ell` is assumed.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PrimalOptimality.lean#L15-L92
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PrimalOptimality.lean#L15-L92

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_60.hex_d2.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PrimalOptimality
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Filter

theorem V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_supporting_inequality
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    {x v : Point d} (hv : IsInfimalMinimizer kernel chi ell x v) :
    ∀ z : Point d,
      ell (x + v) + O3.pairing (-kernel.gradPhi ((1 / chi) • v))
          (z - (x + v)) ≤ ell z := by sorry
