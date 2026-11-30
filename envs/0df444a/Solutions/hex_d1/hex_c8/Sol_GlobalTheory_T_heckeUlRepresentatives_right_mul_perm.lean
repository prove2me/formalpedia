-- Prove2me | solution 1 for GlobalTheory.T.heckeUlRepresentatives_right_mul_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:30:20.194052+00:00
-- url     : https://prove2.me/submissions/3d807fec-28e4-4b69-ab4a-b910589c1642

import Mathlib
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPerm
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
import Theorems.hex_62.hex_81.Thm_GlobalTheory_HeckeFamilyMatrices_ulFam_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → ∀ γ : Lev N l, ∃ π : Equiv.Perm (Fin l), ∀ i, ∃ γ' : Lev N l, ulFam l i * mat γ = mat γ' * ulFam l (π i) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.ulFam_perm | exact GlobalTheory.HeckeFamilyMatrices.ulFam_perm | (intros; apply GlobalTheory.HeckeFamilyMatrices.ulFam_perm <;> assumption)
end _root_.GlobalTheory.T
