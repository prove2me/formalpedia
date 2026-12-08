-- Prove2me | solution 2 for Formalism.GradedWeylDivisibility.leadj_applyWord_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:00:32.505745+00:00
-- url     : https://prove2.me/submissions/1b3a0d7c-e2fd-4e7a-ab2f-7e91ad454244

import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.GradedWeylDivisibility
theorem solution {r n : ℕ} (x : Fin r × Fin r × ℕ) (w : List (Fin r × Fin r × ℕ))
    (F : MvPolynomial (Fin r × Fin n) ℚ) :
    applyWord ℚ (x :: w) F = rowDiv ℚ x.1 x.2.1 x.2.2 (applyWord ℚ w F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
