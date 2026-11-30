-- Prove2me | solution 1 for GlobalTheory.T.heckeTqRepresentatives_cosets_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:32:44.015253+00:00
-- url     : https://prove2.me/submissions/cdd58c73-72f1-450d-9710-1739fd3e1923

import Mathlib
import Definitions.hex_10.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesCosetsDistinct
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_e1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesCosetsDistinctStatement
import Theorems.hex_5f.hex_68.Thm_GlobalTheory_tqFam_cosets_distinct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (σ g : SL(2, ℤ)) (i i' : Fin (q + 1)), q.Prime → tqFam q σ i = mat g * tqFam q σ i' → i = i' := by
  first | exact @GlobalTheory.tqFam_cosets_distinct | exact GlobalTheory.tqFam_cosets_distinct | (intros; apply GlobalTheory.tqFam_cosets_distinct <;> assumption)
end _root_.GlobalTheory.T
