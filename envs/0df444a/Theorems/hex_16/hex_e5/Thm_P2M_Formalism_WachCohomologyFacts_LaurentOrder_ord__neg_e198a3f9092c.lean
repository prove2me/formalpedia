-- Prove2me | Theorems.hex_16.hex_e5.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:17:19.720519+00:00
-- url     : https://prove2.me/theorems/16e51b79-6c98-4e68-90dc-25e4dd49d48c
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order ord  neg e198a3f9092c: P2 M Formalism Wach Cohomology Facts Laurent Order ord  neg e198a3f9092c
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order ord  neg e198a3f9092c construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order ord  neg e198a3f9092c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L182-L187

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c {b : ℤ} (m : ℤ) {x : LaurentSeries k} (hx : Ord b x) :
    Ord (b - ℓ * m) (Φ P (-m) * x) := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ord_Φneg» := P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
