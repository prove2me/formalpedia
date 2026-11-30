-- Prove2me | solution 1 for PI.PrimesDyadicRS.W.claim_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:12:15.635504+00:00
-- url     : https://prove2.me/submissions/1d33019a-c5ec-4294-adc0-fb3fa62f4ed4

import Mathlib
import Definitions.hex_23.hex_11.Def_Formalism_PeriodIntegrals_PrimesDyadicRS
import Definitions.hex_42.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_ThetaDiff
import Definitions.hex_10.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_FloorHalf
import Definitions.hex_1c.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_ClaimOfTwo
import Theorems.hex_15.hex_ef.Thm_PI_PrimesDyadicRS_W_thetaDiff
import Theorems.hex_e8.hex_a3.Thm_PI_PrimesDyadicRS_W_psiTheta
import Theorems.hex_0c.hex_9e.Thm_PI_PrimesDyadicRS_W_claim_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PrimesDyadicRS PI.PrimesDyadicRS.W
namespace PI.PrimesDyadicRS.W
theorem _root_.solution (hS : SmallNat) (hR : RealIneq) : PI.PrimesDyadicRS.Claim :=
  claim_of hS thetaDiff psiTheta hR
end PI.PrimesDyadicRS.W
