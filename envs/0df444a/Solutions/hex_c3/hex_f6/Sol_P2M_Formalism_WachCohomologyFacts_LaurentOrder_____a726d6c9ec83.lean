-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:45:20.530473+00:00
-- url     : https://prove2.me/submissions/f7acca0b-353d-4d1c-a498-9eb425b29e08

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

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
theorem _root_.solution (m : ℤ) (y : LaurentSeries k) : P.ψ (Φ P m * y) = V k m * P.ψ y := P.ψ_φ _ _
end Formalism.WachCohomologyFacts.LaurentOrder
