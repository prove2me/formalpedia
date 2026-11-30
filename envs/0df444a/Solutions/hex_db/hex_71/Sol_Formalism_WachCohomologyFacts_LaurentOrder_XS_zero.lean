-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.XS_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:45.666708+00:00
-- url     : https://prove2.me/submissions/4e9eef25-f63e-4d7d-8574-fed7ebdd2564

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero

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
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (b : ℤ) : XS P b (0 : Fin n → LaurentSeries k) :=
  fun j => ⟨ord_zero b, by simp⟩
end Formalism.WachCohomologyFacts.LaurentOrder
