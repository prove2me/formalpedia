-- Prove2me | Theorems.hex_3b.hex_b0.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_V
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.coeff_V
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:40.621667+00:00
-- url     : https://prove2.me/theorems/3bb0ca54-ee25-47d0-aad9-ac753e6c30f1
-- title:
--   Laurent Order: coeff V
-- statement:
--   The Laurent Order construction uses the coeff V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L81-L81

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.coeff_V (m : ℤ) : (V k m).coeff m = 1 := by sorry
