-- Prove2me | Theorems.hex_36.hex_0b.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_lead
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.T_lead
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:25.242546+00:00
-- url     : https://prove2.me/theorems/360b01e4-2e08-478a-b670-348c7041763c
-- title:
--   Laurent Order: T lead
-- statement:
--   The Laurent Order construction uses the T lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L355-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L355-L360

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.T_lead (hℓ : 3 ≤ ℓ) {b : ℤ} {x : LaurentSeries k} (hx : Ord b x) (hψ : P.ψ x = 0) :
    Ord (cb ℓ b) (P.γ x - x) ∧ (P.γ x - x).coeff (cb ℓ b) = κ P b * x.coeff b := by sorry
