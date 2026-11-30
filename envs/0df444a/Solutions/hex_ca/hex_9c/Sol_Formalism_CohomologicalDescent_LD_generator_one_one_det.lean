-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LD.generator_one_one_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T22:54:18.056369+00:00
-- url     : https://prove2.me/submissions/f75412ad-81ff-4347-b6b3-bd81154d1cc8

import Definitions.hex_c1.hex_d4.Def_Formalism_PieriBlockIdeals_StatementLD
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Theorems.hex_4c.hex_46.Thm_Formalism_CohomologicalDescent_LD_ld_rowGen_X
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LD
theorem _root_.solution : rowGen ℤ 1 1 ldDet = (1 + Polynomial.X) * Polynomial.C ldDet := by
  simp only [ldDet, map_sub, map_mul, ld_rowGen_X]
  norm_num
  ring
end Formalism.CohomologicalDescent.LD
