-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.coe_lH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:22:58.434929+00:00
-- url     : https://prove2.me/submissions/304a8e48-3355-416a-b12e-7ed1e0234f1d

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution : ((lH : gl2C) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] := rfl
end GroundTheory.Automorphic.ArchWhittakerC
