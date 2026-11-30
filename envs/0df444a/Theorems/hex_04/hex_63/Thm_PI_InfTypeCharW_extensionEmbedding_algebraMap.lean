-- Prove2me | Theorems.hex_04.hex_63.Thm_PI_InfTypeCharW_extensionEmbedding_algebraMap
-- name    : PI.InfTypeCharW.extensionEmbedding_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:33.325567+00:00
-- url     : https://prove2.me/theorems/0463e88c-bd6c-4694-9026-f6fad8fcdbf3
-- title:
--   Inf Type Char W: extension Embedding algebra Map
-- statement:
--   The Inf Type Char W construction uses the extension Embedding algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ExtensionEmbeddingAlgebraMap.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ExtensionEmbeddingAlgebraMap.lean#L21-L24

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
import Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.InfTypeCharW
variable {L : Type} [Field L] [NumberField L]

theorem PI.InfTypeCharW.extensionEmbedding_algebraMap (w : InfinitePlace L) (k : L) :
    InfinitePlace.Completion.extensionEmbedding w (algebraMap L w.Completion k) = w.embedding k := by sorry
