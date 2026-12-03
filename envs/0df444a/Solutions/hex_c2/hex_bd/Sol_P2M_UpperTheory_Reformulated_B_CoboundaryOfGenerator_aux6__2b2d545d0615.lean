-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux6__2b2d545d0615
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:59:04.696761+00:00
-- url     : https://prove2.me/submissions/845dc4f5-f3f2-42fb-b4d5-c37d611740bc

import Mathlib
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux6
theorem _root_.solution.{u_1, u_2} :
    ∀ {R : Type u_1} {M : Type u_2} [inst : SMul R M] [inst_1 : TopologicalSpace M] [@DiscreteTopology M inst_1],
      @ContinuousConstSMul R M inst_1 inst := by
  intro R M _ _ _
  exact ⟨fun _ => continuous_of_discreteTopology⟩
end UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux6
