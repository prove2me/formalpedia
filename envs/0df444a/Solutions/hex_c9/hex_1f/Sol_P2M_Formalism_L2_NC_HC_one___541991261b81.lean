-- Prove2me | solution 1 for P2M_Formalism_L2_NC_HC_one___541991261b81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:14.751997+00:00
-- url     : https://prove2.me/submissions/d69dbc0b-4f98-4dd9-b8ca-757b82dd5d3b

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
theorem _root_.solution : (1 : HC E).χ = 1 := rfl
end HC
end Formalism.L2.NC
