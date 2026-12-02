-- Prove2me | solution 1 for Formalism.MainNotions.Ext.induced_type_from_K_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:11:23.530412+00:00
-- url     : https://prove2.me/submissions/132b44f9-f7fa-44e1-9287-6855fcbb6211

import Definitions.hex_e5.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLetters
import Definitions.hex_0b.hex_9e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbPerm
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_50.hex_40.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbTraceSum
import Definitions.hex_42.hex_fe.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLettersHolds
import Theorems.hex_ac.hex_a6.Thm_Formalism_MainNotions_Ext_trace_sum_over_letters_holds
import Theorems.hex_ac.hex_ae.Thm_Formalism_MainNotions_GL3Theta_induced_cm_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.StandardLatticesGL3.admG1 D := ⟨Formalism.MainNotions.GL3Theta.induced_cm_type D, trace_sum_over_letters_holds D⟩
end Formalism.MainNotions.Ext
