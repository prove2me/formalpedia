-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Top.prime_count_bound_rs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:03:51.06431+00:00
-- url     : https://prove2.me/submissions/f89eaa4d-2e39-46d3-82c1-aecf9be71569

import Definitions.hex_78.hex_72.Def_Formalism_PieriBlockIdeals_StatementTop
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_d4.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeCount
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Theorems.hex_16.hex_16.Thm_prime_count_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Top
namespace Formalism.CohomologicalDescent.Top
theorem _root_.solution : Formalism.CohomologicalDescent.LogSmallConstantBounds.PrimeCountingBound := prime_count_bound
end Formalism.CohomologicalDescent.Top
