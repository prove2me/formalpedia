-- Prove2me | solution 1 for GlobalTheory.T.exists_cuspForm_gammaOne_of_nebentypus_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:22:39.397612+00:00
-- url     : https://prove2.me/submissions/8d49cb21-751e-4ae7-bee4-d1e47e4e67ab

import Mathlib
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidal
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidalStatement
import Theorems.hex_7a.hex_17.Thm_GlobalTheory_HeckeFamilyMatrices_cuspForm_of_chiInv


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
theorem _root_.solution : ∀ (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (G : ℍ → ℂ), 0 < N → CuspAll k G → ChiInv k N N χ G → ∃ f : CuspForm (Gamma1 N) k, ⇑f = G := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.cuspForm_of_chiInv | exact GlobalTheory.HeckeFamilyMatrices.cuspForm_of_chiInv | (intros; apply GlobalTheory.HeckeFamilyMatrices.cuspForm_of_chiInv <;> assumption)
end _root_.GlobalTheory.T
