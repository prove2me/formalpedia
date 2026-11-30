-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.stepPot_disc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:00.106005+00:00
-- url     : https://prove2.me/submissions/a4832648-74f8-47bc-9ac4-49d81adccdff

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_two
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gram_signature_two_one_det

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
theorem _root_.solution (z : ℂ) : stepPot 2 1 1 !![1, 0; z, 1] = 0 := by
  have : stepPot 2 1 1 !![1, 0; z, 1] = gramLog (sigForm 2 1) 2 !![1, 0; z, 1] := by
    simp [stepPot]
  rw [this, gramLog, det_head_two, gram_signature_two_one_det]
  simp
end GlobalTheory.CompanionTheory.Ar.PB.Model
