-- Prove2me | solution 1 for GlobalTheory.PolarU.matG_expt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:39.675432+00:00
-- url     : https://prove2.me/submissions/668abf7d-729f-4110-849d-0270cbe17402

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Theorems.hex_6f.hex_11.Thm_GlobalTheory_PolarU_pY_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}
namespace GlobalTheory.PolarU
theorem _root_.solution (T : GrpData p q) (B : Fin p → Fin q → ℂ) :
    matG T (T.expt (pY B)) = NormedSpace.exp (pY B) := by
  exact T.expt_cov (pY B) (show pY B ∈ upq p q ∧ IsPC (pY B) from pY_mem B).1
end GlobalTheory.PolarU
