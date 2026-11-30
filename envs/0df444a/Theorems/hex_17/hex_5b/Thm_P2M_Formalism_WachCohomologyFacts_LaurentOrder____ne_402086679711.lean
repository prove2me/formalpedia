-- Prove2me | Theorems.hex_17.hex_5b.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:05.130227+00:00
-- url     : https://prove2.me/theorems/175b6010-cfad-5437-a6c0-753070499678
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order    ne 402086679711: P2 M Formalism Wach Cohomology Facts Laurent Order    ne 402086679711
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order    ne 402086679711 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order    ne 402086679711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L162-L168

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711 (hℓ : 1 ≤ ℓ) : ψ₁ P ≠ 0 := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ₁_ne» := P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
