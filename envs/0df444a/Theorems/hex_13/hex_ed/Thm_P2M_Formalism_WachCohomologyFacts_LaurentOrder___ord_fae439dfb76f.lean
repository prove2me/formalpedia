-- Prove2me | Theorems.hex_13.hex_ed.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:32:24.387963+00:00
-- url     : https://prove2.me/theorems/13ed425b-1c19-5bc8-91b4-4c5a2ecd30c4
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   ord fae439dfb76f: P2 M Formalism Wach Cohomology Facts Laurent Order   ord fae439dfb76f
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   ord fae439dfb76f construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   ord fae439dfb76f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L288-L290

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f {j : ℤ} {x : LaurentSeries k} (hx : Ord j x) : Ord j (P.γ x) := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«γ_ord» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f
