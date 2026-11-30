-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.unconditional_first_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:39.579071+00:00
-- url     : https://prove2.me/submissions/194ab931-0fa6-4c48-af1e-f08cc4d336cd

import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
import Definitions.hex_27.hex_00.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_TotallyRealRoots
import Theorems.hex_6d.hex_ca.Thm_Formalism_RepresentationBoundsCohomology_N2_cost_bound
import Theorems.hex_f9.hex_29.Thm_Formalism_RepresentationBoundsCohomology_N2_first_descent_of_cost_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : Stat1 := first_descent_of_cost_bound cost_bound
end Formalism.RepresentationBoundsCohomology.N2
