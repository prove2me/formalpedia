-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdicCompl.exists_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:17.947284+00:00
-- url     : https://prove2.me/submissions/b115413d-5892-44eb-a16d-cba27915b169

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Theorems.hex_f3.hex_2f.Thm_GlobalTheory_CompanionTheory_AdicCompl_completion_complete
import Theorems.hex_ba.hex_c1.Thm_GlobalTheory_CompanionTheory_AdicCompl_completion_surj
import Theorems.hex_f7.hex_4e.Thm_GlobalTheory_CompanionTheory_AdicCompl_completion_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdicCompl
namespace GlobalTheory.CompanionTheory.AdicCompl
theorem _root_.solution : ∀ (B : Type) [CommRing B] (π : B),
    ∃ (T : Type) (_ : CommRing T) (g : B →+* T), IsCompl π g := by
  intro B _ π
  exact ⟨AdicCompletion (Ideal.span {π}) B, inferInstance,
    algebraMap B (AdicCompletion (Ideal.span {π}) B),
    { compl := completion_complete B π
      surj := completion_surj B π
      inj := completion_inj B π }⟩
end GlobalTheory.CompanionTheory.AdicCompl
