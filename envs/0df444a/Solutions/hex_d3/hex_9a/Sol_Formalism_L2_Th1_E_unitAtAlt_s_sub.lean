-- Prove2me | solution 1 for Formalism.L2.Th1.E.unitAtAlt.s_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:08.396298+00:00
-- url     : https://prove2.me/submissions/ba997888-33e5-4df3-b6ec-244727d04304

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_b8.hex_29.Thm_Formalism_L2_Th1_E_unitAtAlt_s_add
import Theorems.hex_52.hex_e5.Thm_Formalism_L2_Th1_E_unitAtAlt_s_neg
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.Th1.E.unitAtAlt
theorem _root_.solution {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact s_add ha (s_neg hb)
end Formalism.L2.Th1.E.unitAtAlt
