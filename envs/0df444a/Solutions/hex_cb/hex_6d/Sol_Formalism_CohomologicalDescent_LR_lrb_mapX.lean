-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.lrb_mapX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T22:54:09.650371+00:00
-- url     : https://prove2.me/submissions/b7714b1c-2c70-4240-9340-e15e9bf3477c

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_c1.hex_d4.Def_Formalism_PieriBlockIdeals_StatementLD
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast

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
open Formalism.GradedWeylDivisibility
variable (R : Type*) [CommRing R] (p q : ℕ)
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : Polynomial.mapAlgHom (res R p q) Polynomial.X = Polynomial.X := by
  rw [Polynomial.coe_mapAlgHom, Polynomial.map_X]
end Formalism.CohomologicalDescent.LR
