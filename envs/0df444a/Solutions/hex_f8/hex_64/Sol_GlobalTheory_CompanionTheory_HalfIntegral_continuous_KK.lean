-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.continuous_KK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:57.998491+00:00
-- url     : https://prove2.me/submissions/c69bc804-332d-4727-9ac2-38c0ec9eeeef

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
import Theorems.hex_c3.hex_64.Thm_GlobalTheory_CompanionTheory_HalfIntegral_hasDerivAt_KK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral
namespace GlobalTheory.CompanionTheory.HalfIntegral
theorem _root_.solution (α β : ℂ) : Continuous fun t : ℝ => KK α β 1 t :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_KK α β t).continuousAt
end GlobalTheory.CompanionTheory.HalfIntegral
