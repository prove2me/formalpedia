-- Prove2me | solution 1 for P2M_Formalism_L2_NC_HC_mul___082d14869b16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:08:56.004689+00:00
-- url     : https://prove2.me/submissions/77b7f8f3-bf5c-45f1-8d7a-46bdb7a2e87c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.NC
namespace HC
theorem _root_.solution (χ ψ : HC E) : (χ * ψ).χ = χ.χ * ψ.χ := rfl
end HC
end Formalism.L2.NC
