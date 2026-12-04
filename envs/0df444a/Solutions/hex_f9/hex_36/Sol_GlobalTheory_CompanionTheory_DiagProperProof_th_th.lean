-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiagProperProof.th_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:11.650191+00:00
-- url     : https://prove2.me/submissions/f665b7aa-93bd-4058-af4c-9501b9298c53

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_CompanionTheory_DiagProperProof_th_val
import Theorems.hex_65.hex_0e.Thm_GlobalTheory_CompanionTheory_DiagProperProof_th_inv_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _
namespace GlobalTheory.CompanionTheory.DiagProperProof
theorem _root_.solution (g : GL (Fin n) ℂ) : θ (θ g) = g := by
  apply Units.ext
  rw [th_val, th_inv_val, Matrix.conjTranspose_conjTranspose]
end GlobalTheory.CompanionTheory.DiagProperProof
