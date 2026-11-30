-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.V_mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:45:24.164108+00:00
-- url     : https://prove2.me/submissions/8c318797-7066-4908-8d7d-874cfcc011c3

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_8d.hex_4d.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (m : ℤ) : V k m * V k (-m) = 1 := by
  rw [V_mul, add_neg_cancel]; rfl
end Formalism.WachCohomologyFacts.LaurentOrder
