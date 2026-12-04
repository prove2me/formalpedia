-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.lri_intQ_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:38:09.324574+00:00
-- url     : https://prove2.me/submissions/0c2fa5e7-a5e6-4cbc-9335-4586ea6c3421

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (r : ℕ) : Function.Injective (intQ r r) := by
  intro x y h
  rw [lrc_intQ_apply, lrc_intQ_apply] at h
  exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) h
end Formalism.CohomologicalDescent.LR
