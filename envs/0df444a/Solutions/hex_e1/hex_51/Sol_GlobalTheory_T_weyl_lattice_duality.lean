-- Prove2me | solution 1 for GlobalTheory.T.weyl_lattice_duality
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:13.370828+00:00
-- url     : https://prove2.me/submissions/c0e97851-af2e-4fc9-b95b-6f71dc6ac91a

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
theorem solution : WeylLatticeDuality.Stmt := by
  first | exact @GlobalTheory.WeylLatDualProof.mainProof | exact GlobalTheory.WeylLatDualProof.mainProof | (intros; apply GlobalTheory.WeylLatDualProof.mainProof <;> assumption)
