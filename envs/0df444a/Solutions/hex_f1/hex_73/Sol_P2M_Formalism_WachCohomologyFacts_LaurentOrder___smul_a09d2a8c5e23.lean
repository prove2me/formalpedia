-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:11:15.840434+00:00
-- url     : https://prove2.me/submissions/81ed38d7-5807-4f01-b41a-17fd8f515b42

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_08.hex_38.Thm_Formalism_WachCohomologyFacts_LaurentOrder_smul_eq_single
import Theorems.hex_6e.hex_1e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482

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
theorem _root_.solution (r : k) (x : LaurentSeries k) : P.ψ (r • x) = r • P.ψ x := by
  rw [smul_eq_single, ← φ_single0 P, P.ψ_φ, ← smul_eq_single]
end Formalism.WachCohomologyFacts.LaurentOrder
