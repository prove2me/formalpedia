-- Prove2me | Theorems.hex_08.hex_38.Thm_Formalism_WachCohomologyFacts_LaurentOrder_smul_eq_single
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.smul_eq_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:49.268828+00:00
-- url     : https://prove2.me/theorems/08387c25-7108-493b-b010-a6f5617fd858
-- title:
--   Laurent Order: smul eq single
-- statement:
--   The Laurent Order construction uses the smul eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L99-L103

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.smul_eq_single (r : k) (x : LaurentSeries k) : r • x = HahnSeries.single 0 r * x := by sorry
