-- Prove2me | solution 1 for GlobalTheory.T.qexpansion_on_all_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:12:38.568901+00:00
-- url     : https://prove2.me/submissions/7afc6f6e-6b9b-4a1e-bfc5-94c4ac57c1b7

import Mathlib
import Definitions.hex_75.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QexpansionOnAllComponents
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QexpansionOnAllComponentsStatement
import Theorems.hex_c9.hex_9f.Thm_GlobalTheory_RealMult_qExpansionOnAll_of_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DelignePappasModel → GlobalTheory.Published.HilbertQExpansion → GlobalTheory.RealMult.QExpansionOnAll := by
  first | exact @GlobalTheory.RealMult.qExpansionOnAll_of_model | exact GlobalTheory.RealMult.qExpansionOnAll_of_model | (intros; apply GlobalTheory.RealMult.qExpansionOnAll_of_model <;> assumption)
end _root_.GlobalTheory.T
