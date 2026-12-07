-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfIntPR.re_u
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:38.056702+00:00
-- url     : https://prove2.me/submissions/131554e9-aaf3-4be4-af47-0fe6adbfe793

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
theorem solution (Y T : ℝ) : ((Y : ℂ) - I * (T : ℂ)).re = Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
