-- Prove2me | solution 2 for GlobalTheory.T.weyl_lattice_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:22.191287+00:00
-- url     : https://prove2.me/submissions/fb667c27-1b3e-4173-aae2-e90771da8f98

import Mathlib
import Definitions.hex_ce.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MainProof
import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_a5.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MainProofStatement
import Theorems.hex_f3.hex_84.Thm_GlobalTheory_WeylLatDualProof_mainProof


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
theorem _root_.solution : WeylLatticeDuality.Stmt := by
  first | exact @GlobalTheory.WeylLatDualProof.mainProof | exact GlobalTheory.WeylLatDualProof.mainProof | (intros; apply GlobalTheory.WeylLatDualProof.mainProof <;> assumption)
end _root_.GlobalTheory.T
