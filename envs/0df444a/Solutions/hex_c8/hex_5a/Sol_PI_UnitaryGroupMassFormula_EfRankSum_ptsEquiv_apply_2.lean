-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.EfRankSum.ptsEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:43:42.731666+00:00
-- url     : https://prove2.me/submissions/39a37685-8512-439c-b382-642af3eea609

import Definitions.hex_87.hex_0b.Def_Formalism_PeriodIntegrals_EfRankSum
import Definitions.hex_84.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RamificationRankSum_Points
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.EfRankSum
open Formalism.MainNotions.Gaps.EtaleWeightGaps IsLocalRing
theorem solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (A : Type) [CommRing A] [Algebra O A] (ζ : Pts O A) :
    ((ptsEquiv O A ζ : (maximalIdeal O).primesOver ↥(As O A)) : Ideal ↥(As O A)) = ζ.asIdeal := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
