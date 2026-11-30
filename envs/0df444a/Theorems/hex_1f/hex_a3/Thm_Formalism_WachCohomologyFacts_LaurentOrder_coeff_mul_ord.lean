-- Prove2me | Theorems.hex_1f.hex_a3.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_mul_ord
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.coeff_mul_ord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:21.563334+00:00
-- url     : https://prove2.me/theorems/1fa3083e-4ade-5183-8a2e-e36dccb4779f
-- title:
--   Laurent Order: coeff mul ord
-- statement:
--   The Laurent Order construction uses the coeff mul ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L61-L75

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.coeff_mul_ord {i j : ℤ} {x y : LaurentSeries k} (hx : Ord i x) (hy : Ord j y) :
    (x * y).coeff (i + j) = x.coeff i * y.coeff j := by sorry
