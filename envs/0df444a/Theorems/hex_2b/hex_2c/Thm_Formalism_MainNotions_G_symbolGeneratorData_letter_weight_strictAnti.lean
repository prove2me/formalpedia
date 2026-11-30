-- Prove2me | Theorems.hex_2b.hex_2c.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_weight_strictAnti
-- name    : Formalism.MainNotions.G.symbolGeneratorData.letter_weight_strictAnti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:57.482638+00:00
-- url     : https://prove2.me/theorems/2b2caeec-abd9-43fd-b5b8-98b45c8d992d
-- title:
--   symbol Generator Data: letter weight strict Anti
-- statement:
--   The symbol Generator Data construction uses the letter weight strict Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L149-L155

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)

theorem Formalism.MainNotions.G.symbolGeneratorData.letter_weight_strictAnti (hp : 1 < p) : StrictAnti (omL F j p) := by sorry
