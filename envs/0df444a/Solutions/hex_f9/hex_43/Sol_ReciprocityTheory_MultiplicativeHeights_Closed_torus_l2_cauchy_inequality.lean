-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.torus_l2_cauchy_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:59:19.826728+00:00
-- url     : https://prove2.me/submissions/8a46d878-8b25-4a16-9b45-2ea991f324fc

import Definitions.hex_26.hex_45.Def_ReciprocityTheory_SemistableReduction_SJCore
import Definitions.hex_89.hex_c3.Def_ReciprocityTheory_SemistableReduction_SjHolds
import Definitions.hex_02.hex_9e.Def_ReciprocityTheory_SemistableReduction_LagrangeIdealLiftsFact
import Definitions.hex_a5.hex_f4.Def_ReciprocityTheory_SemistableReduction_HeightLowerBound
import Definitions.hex_50.hex_f4.Def_ReciprocityTheory_SemistableReduction_IntCores
import Definitions.hex_f4.hex_30.Def_ReciprocityTheory_SemistableReduction_TorusMean
import Definitions.hex_8b.hex_7f.Def_ReciprocityTheory_SemistableReduction_TorusLex
import Definitions.hex_32.hex_9c.Def_ReciprocityTheory_SemistableReduction_GramOfLinearOrder
import Definitions.hex_0b.hex_4a.Def_ReciprocityTheory_SemistableReduction_SphereTorus
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Theorems.hex_4a.hex_5f.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_torusMeanBasic
import Theorems.hex_28.hex_6f.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_torusCoeff
import Theorems.hex_ba.hex_ca.Thm_ReciprocityTheory_MultiplicativeHeights_torusLex_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights
namespace ReciprocityTheory.MultiplicativeHeights.Closed
theorem _root_.solution : TorusL2Cauchy := (torusLex_holds torusMeanBasic torusCoeff).2
end ReciprocityTheory.MultiplicativeHeights.Closed
