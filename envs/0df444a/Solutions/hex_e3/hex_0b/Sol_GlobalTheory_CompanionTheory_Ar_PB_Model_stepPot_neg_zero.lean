-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.stepPot_neg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:58:37.408148+00:00
-- url     : https://prove2.me/submissions/59ead8f5-8c52-4a8f-902a-fa6651ad9bc0

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (z : ℂ) :
    stepPot 2 0 0 !![1, 0; z, 1] = (1 / 2) * Real.log (1 + ‖z‖ ^ 2) := by
  have : stepPot 2 0 0 !![1, 0; z, 1] = gramLog (sigForm 2 0) 1 !![1, 0; z, 1] := by
    simp [stepPot]
  have h : gramOf (sigForm 2 0) !![1, 0; z, 1] 0 0 = -((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [gramOf, sigForm, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Complex.conj_mul']
    ring
  rw [this, gramLog, det_head_one, h, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
end GlobalTheory.CompanionTheory.Ar.PB.Model
