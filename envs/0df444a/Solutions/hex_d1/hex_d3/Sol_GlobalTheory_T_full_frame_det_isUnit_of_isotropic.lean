-- Prove2me | solution 1 for GlobalTheory.T.full_frame_det_isUnit_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:07.618587+00:00
-- url     : https://prove2.me/submissions/4b04a08e-ceff-4d5d-ba28-2eccb9524dbf

import Mathlib
import Definitions.hex_f7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropic
import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropicStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_WholeFlag_Glue_isUnit_det_fullFrame_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)), IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det → (∀ i k, (U.transpose * J * U) i k ∈ IsLocalRing.maximalIdeal R) → IsUnit (fullFrame U J (leftInv U τ)).det := by
  first | exact @GlobalTheory.WholeFlag.Glue.isUnit_det_fullFrame_local | exact GlobalTheory.WholeFlag.Glue.isUnit_det_fullFrame_local | (intros; apply GlobalTheory.WholeFlag.Glue.isUnit_det_fullFrame_local <;> assumption)
end _root_.GlobalTheory.T
