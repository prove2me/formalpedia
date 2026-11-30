-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.relative_determinant_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:46:12.349358+00:00
-- url     : https://prove2.me/submissions/4e96a34c-1331-45e3-a8c2-149e86183a73

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_c5.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_determinant_norm_one_of_unit_disc
import Theorems.hex_3b.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_unitDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (D : D7) : DetIdealsKernelNormOne D := DN.determinant_norm_one_of_unit_disc D (DN.unitDisc D)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
