-- Prove2me | solution 1 for GlobalTheory.T.exists_permutation_leading_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:00.707915+00:00
-- url     : https://prove2.me/submissions/34966164-5cdd-4911-b613-4ac55ed35b57

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinors
import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_2f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinorsStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_d1.hex_ab.Thm_GlobalTheory_exists_perm_isUnit_leading_minors_localRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsLocalRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R), IsUnit M.det → ∃ w : Equiv.Perm (Fin m), ∀ (k : ℕ) (hk : k ≤ m), IsUnit ((M.submatrix id w).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  first | exact @GlobalTheory.exists_perm_isUnit_leading_minors_localRing | exact GlobalTheory.exists_perm_isUnit_leading_minors_localRing | (intros; apply GlobalTheory.exists_perm_isUnit_leading_minors_localRing <;> assumption)
end _root_.GlobalTheory.T
