-- Prove2me | Theorems.hex_15.hex_0c.Thm_Formalism_WachCohomologyFacts_LaurentOrder_psi_order_zero_of_order
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.psi_order_zero_of_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:50.445425+00:00
-- url     : https://prove2.me/theorems/150c35d6-c3f5-4df9-a897-8056828f43b4
-- title:
--   Laurent Order: psi order zero of order
-- statement:
--   The Laurent Order construction uses the psi order zero of order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L118-L122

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.psi_order_zero_of_order {c : ℤ} (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) {x : LaurentSeries k} (hx : Ord c x) :
    Ord 0 (P.ψ x) := by sorry
