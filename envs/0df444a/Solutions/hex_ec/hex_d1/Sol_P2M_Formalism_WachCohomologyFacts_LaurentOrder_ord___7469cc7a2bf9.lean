-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:01:12.185889+00:00
-- url     : https://prove2.me/submissions/7117c820-6570-480c-8963-388d9a667f3c

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_dd.hex_98.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_V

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
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (m : ℤ) : Ord ((ℓ : ℤ) * m) (Φ P m) := P.φ_ord m _ (ord_V m)
end Formalism.WachCohomologyFacts.LaurentOrder
