-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:35.460337+00:00
-- url     : https://prove2.me/submissions/5744305f-1c57-48c8-b45c-33756f50392f

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_17.hex_5b.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711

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
theorem _root_.solution [CharP k ℓ] (hℓ : 2 ≤ ℓ) (b : ℤ) : κ P b ≠ 0 := by
  unfold κ
  split_ifs with h
  · exact neg_ne_zero.mpr (div_ne_zero P.hc₀ (ψ₁_ne P (by omega)))
  · refine mul_ne_zero ?_ P.hc₀
    rw [Ne, CharP.intCast_eq_zero_iff k ℓ b]
    exact h
end Formalism.WachCohomologyFacts.LaurentOrder
