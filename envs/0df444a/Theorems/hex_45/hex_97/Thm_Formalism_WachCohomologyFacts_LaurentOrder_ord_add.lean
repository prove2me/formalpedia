-- Prove2me | Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:16:01.085669+00:00
-- url     : https://prove2.me/theorems/4597b0af-d52c-50e4-87c2-a0c618062674
-- title:
--   Laurent Order: ord add
-- statement:
--   The Laurent Order construction uses the ord add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L13-L14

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_add {j : ℤ} {x y : LaurentSeries k} (hx : Ord j x) (hy : Ord j y) : Ord j (x + y) := by sorry
