-- Prove2me | solution 1 for GlobalTheory.genusMassAt_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:29.383746+00:00
-- url     : https://prove2.me/submissions/778f8790-6711-4785-bf04-a455f3523a37

import Mathlib
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdAll
import Definitions.hex_5f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GenusMassAtTwo
import Theorems.hex_31.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_genusMassAt_of
import Theorems.hex_96.hex_04.Thm_GlobalTheory_genusMassStd_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
theorem solution : ∀ D : Formalism.BasicNotions.D7, Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.GenusMassAt D 2 := by
  exact fun D => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.genusMassAt_of D (genusMassStd_all D) 2
