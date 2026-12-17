-- Prove2me | solution 1 for GlobalTheory.T.exists_cell_of_leading_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:37.856849+00:00
-- url     : https://prove2.me/submissions/8255f1d5-03cb-450e-8600-beabf6dc9411

import Mathlib
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinors
import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_aa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinorsStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7a.hex_0e.Thm_GlobalTheory_ShFam_Cell_exists_inCell_of_leadingMinors_isUnit
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (w : Equiv.Perm (Fin m)), (∀ (k : ℕ) (hk : k ≤ m), IsUnit ((M.submatrix id w).submatrix (Fin.castLE hk) (Fin.castLE hk)).det) → ∃ a, GlobalTheory.ShFam.Cell.InCell M w a := by
  first | exact @GlobalTheory.ShFam.Cell.exists_inCell_of_leadingMinors_isUnit | exact GlobalTheory.ShFam.Cell.exists_inCell_of_leadingMinors_isUnit | (intros; apply GlobalTheory.ShFam.Cell.exists_inCell_of_leadingMinors_isUnit <;> assumption)
end _root_.GlobalTheory.T
