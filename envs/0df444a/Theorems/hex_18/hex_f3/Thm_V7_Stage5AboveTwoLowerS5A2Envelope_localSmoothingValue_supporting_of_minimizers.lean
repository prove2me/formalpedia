-- Prove2me | Theorems.hex_18.hex_f3.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_localSmoothingValue_supporting_of_minimizers
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_supporting_of_minimizers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:55.723846+00:00
-- url     : https://prove2.me/theorems/18f365d6-07b9-490d-91b2-385fe7ce6fe6
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: local Smoothing Value supporting of minimizers
-- statement:
--   A minimizer supplies a genuine global supporting vector for the literal
--   infimal value.  The proof combines the locally built nonsmooth optimality
--   relation with first-order convexity of the smooth kernel.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeSupport.lean#L11-L59
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeSupport.lean#L11-L59

import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.localSmoothingValue_supporting_of_minimizers
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hconvPhi : O3.IsConvexObjective kernel.phi)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    {x z v w : Point d}
    (hv : IsInfimalMinimizer kernel chi ell x v)
    (hw : IsInfimalMinimizer kernel chi ell z w) :
    localSmoothingValue kernel chi ell x +
        O3.pairing (-kernel.gradPhi ((1 / chi) • v)) (z - x) ≤
      localSmoothingValue kernel chi ell z := by sorry
