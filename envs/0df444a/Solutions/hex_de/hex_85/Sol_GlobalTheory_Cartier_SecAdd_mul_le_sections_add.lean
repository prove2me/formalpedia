-- Prove2me | solution 1 for GlobalTheory.Cartier.SecAdd.mul_le_sections_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:32.202157+00:00
-- url     : https://prove2.me/submissions/07a7ee44-2e4a-4bff-8c35-550132272566

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecAdd
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.Cartier.SecAdd
theorem _root_.solution (D E : CartierDiv X) :
    D.sections * E.sections ≤ (D + E).sections :=
  Submodule.mul_le.2 fun _ hm _ hn => mem_sections.2 fun x =>
    (mem_sections.1 hm x).mul (mem_sections.1 hn x)
end GlobalTheory.Cartier.SecAdd
