-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:30.912441+00:00
-- url     : https://prove2.me/submissions/6cf9c89e-cf95-4fef-b5ab-134f3456824a

import Definitions.hex_a0.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorTraceFormula
import Definitions.hex_1d.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfAdmitted
import Theorems.hex_ce.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_denominator_sharp_of
import Theorems.hex_84.hex_41.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypicProjectorTheoremField_of_sharp_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h5 : adm5 D) : IsotypicProjectorTheoremField D :=
  isotypicProjectorTheoremField_of_sharp_bound D h2 (invariant_denominator_sharp_of D h2 h5)
end Formalism.MainNotions.G.GLWeightTheory
