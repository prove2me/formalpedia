-- Prove2me | Theorems.hex_47.hex_7f.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_add
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.Gam_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:14.231486+00:00
-- url     : https://prove2.me/theorems/477f1d17-9c2a-40ce-bc44-b4985642c4ed
-- title:
--   Laurent Order: Gam add
-- statement:
--   The Laurent Order construction uses the Gam add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L403-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L403-L405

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
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)

theorem Formalism.WachCohomologyFacts.LaurentOrder.Gam_add (x y : Fin n → LaurentSeries k) : Gam P g (x + y) = Gam P g x + Gam P g y := by sorry
