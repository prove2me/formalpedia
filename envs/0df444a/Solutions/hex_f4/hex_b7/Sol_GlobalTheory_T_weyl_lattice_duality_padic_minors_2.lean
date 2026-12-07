-- Prove2me | solution 2 for GlobalTheory.T.weyl_lattice_duality_padic_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:09.501064+00:00
-- url     : https://prove2.me/submissions/be6f8127-5904-44a9-a3b6-65de0742efac

import Mathlib
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_fb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinorsStatement
import Theorems.hex_c8.hex_7a.Thm_GlobalTheory_WeylLatDualPf_stmt_holds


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
  first | exact @GlobalTheory.WeylLatDualPf.stmt_holds | exact GlobalTheory.WeylLatDualPf.stmt_holds | (intros; apply GlobalTheory.WeylLatDualPf.stmt_holds <;> assumption)
end _root_.GlobalTheory.T
