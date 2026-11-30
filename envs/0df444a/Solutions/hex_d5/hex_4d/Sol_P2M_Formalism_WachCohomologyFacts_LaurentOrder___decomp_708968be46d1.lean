-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_708968be46d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:11:12.2839+00:00
-- url     : https://prove2.me/submissions/dc636b92-6b12-45fe-a25c-f63ec78d0783

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_86.hex_d7.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b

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
theorem _root_.solution (m : ℤ) (x : LaurentSeries k) : x = Φ P m * (Φ P (-m) * x) := by
  rw [← mul_assoc, Φ_mul_neg, one_mul]
end Formalism.WachCohomologyFacts.LaurentOrder
