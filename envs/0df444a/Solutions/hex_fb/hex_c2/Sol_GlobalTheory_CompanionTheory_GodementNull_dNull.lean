-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementNull.dNull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:33.87448+00:00
-- url     : https://prove2.me/submissions/9f0f159e-72b1-4963-a772-7bd2897f8f17

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_6b.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesEqZero
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateTermsVanish
import Theorems.hex_25.hex_14.Thm_GlobalTheory_CompanionTheory_Det_volume_det_fin_two_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementNull
namespace GlobalTheory.CompanionTheory.GodementNull
theorem _root_.solution : Ad3.LR.DNull :=
  GlobalTheory.CompanionTheory.Det.volume_det_fin_two_eq_zero
end GlobalTheory.CompanionTheory.GodementNull
