-- Prove2me | solution 1 for GlobalTheory.T.nebentypus_oldformTraceToGammaOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:52:22.895787+00:00
-- url     : https://prove2.me/submissions/a7f37b88-9908-4bde-9ac5-2d0aded793ad

import Mathlib
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_26.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZeroStatement
import Theorems.hex_6a.hex_a5.Thm_GlobalTheory_HeckeFamilyMatrices_chiInv_trOld


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (χ : DirichletCharacter ℂ N) (G : ℍ → ℂ), 0 < N → l.Prime → ChiInv k N (N * l) χ G → ChiInv k N N χ (trOld k N l a b h G) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.chiInv_trOld | exact GlobalTheory.HeckeFamilyMatrices.chiInv_trOld | (intros; apply GlobalTheory.HeckeFamilyMatrices.chiInv_trOld <;> assumption)
end _root_.GlobalTheory.T
