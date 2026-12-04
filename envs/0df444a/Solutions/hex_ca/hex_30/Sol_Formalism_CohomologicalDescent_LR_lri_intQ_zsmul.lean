-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.lri_intQ_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:49.240119+00:00
-- url     : https://prove2.me/submissions/fbf873c1-34d7-4a28-9408-0271fadc4690

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe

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
theorem _root_.solution (r : ℕ) (z : ℤ) (x : MvPolynomial (Fin r × Fin r) ℤ) :
    intQ r r (z • x) = (z : ℚ) • intQ r r x := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]
end Formalism.CohomologicalDescent.LR
