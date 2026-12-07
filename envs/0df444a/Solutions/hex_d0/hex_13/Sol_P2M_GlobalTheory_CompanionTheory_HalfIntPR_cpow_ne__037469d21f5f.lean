-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HalfIntPR_cpow_ne__037469d21f5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:02.647943+00:00
-- url     : https://prove2.me/submissions/d36f2fe8-41c6-43f9-8bac-9f9ae995cb3d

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
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution {x : ℂ} (hx : x ≠ 0) (w : ℂ) : x ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hx]; exact Complex.exp_ne_zero _
end GlobalTheory.CompanionTheory.HalfIntPR
