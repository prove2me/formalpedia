-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.unitCompletionData_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:05.15172+00:00
-- url     : https://prove2.me/submissions/36360413-91e9-414b-8924-371b4dc902a9

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Theorems.hex_85.hex_fe.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_assumptions
import Theorems.hex_19.hex_48.Thm_V7_Stage5AboveTwoLowerS5F_completionData_assumptions


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    LowerCompletionAssumptions (unitCompletionData p d T algorithm hT hTd) := by
  apply completionData_assumptions
  · exact hp
  · exact hd
  · exact repairKernel_assumptions hp hd
  · rfl
  · rfl
  · rfl
  · rfl
end V7.Stage5AboveTwoLowerS5F
