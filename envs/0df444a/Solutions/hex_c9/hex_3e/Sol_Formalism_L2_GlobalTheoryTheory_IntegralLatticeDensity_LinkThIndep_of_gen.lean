-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThIndep_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:05.059303+00:00
-- url     : https://prove2.me/submissions/fa251d20-9eb8-45fc-86ca-ea2a1a4c50a3

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Theorems.hex_d4.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfIntRec_of_gen
import Theorems.hex_48.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_parts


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (hA : HfGenRec) (hB : SelfDualRec) : LinkThIndep :=
  LinkThIndep_of_parts (HfIntRec_of_gen hA) hB
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
