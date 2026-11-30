-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.kerCoimSC_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:10.629112+00:00
-- url     : https://prove2.me/submissions/2987bc6a-10af-444c-9bd8-f33160c134c4

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {C : Type*} [Category C] [Abelian C] {P Q : C} (α : P ⟶ Q)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : (kerCoimSC α).ShortExact :=
  ShortComplex.ShortExact.mk' ((kerCoimSC α).exact_of_g_is_cokernel
    (cokernelIsCokernel (kernel.ι α))) (inferInstanceAs (Mono (kernel.ι α)))
    (inferInstanceAs (Epi (Abelian.coimage.π α)))
end GroundTheory.Arith.SchemeCoh
