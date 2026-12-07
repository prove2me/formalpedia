-- Prove2me | solution 1 for GlobalTheory.T.sections_add_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:20.829657+00:00
-- url     : https://prove2.me/submissions/6ecb8cee-7705-4832-ba72-d4a6a9e9f840

import Mathlib
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisorStatement
import Theorems.hex_89.hex_47.Thm_GlobalTheory_Cartier_SecAdd_sections_add
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    (D + E).sections = D.sections * E.sections := by
  first | exact @GlobalTheory.Cartier.SecAdd.sections_add | exact GlobalTheory.Cartier.SecAdd.sections_add | (intros; apply GlobalTheory.Cartier.SecAdd.sections_add <;> assumption)
end _root_.GlobalTheory.T
