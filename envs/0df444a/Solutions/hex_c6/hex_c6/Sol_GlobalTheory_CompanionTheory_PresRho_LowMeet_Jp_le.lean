-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.LowMeet.Jp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:01.720128+00:00
-- url     : https://prove2.me/submissions/989fa8e2-a5ab-4e26-adcf-c508fd3cf61b

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
import Theorems.hex_94.hex_aa.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_mul_sq_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho.LowMeet
theorem _root_.solution : Jp n ≤ lowSq n ⊔ vermaIdeal (rhoVec n) := by
  refine sup_le le_sup_right (Submodule.span_le.2 ?_)
  rintro _ ⟨u, i, j, hij, rfl⟩
  exact mul_sq_mem u hij
end GlobalTheory.CompanionTheory.PresRho.LowMeet
