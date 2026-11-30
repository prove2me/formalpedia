-- Prove2me | Theorems.hex_1b.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_card_le
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Jp_card_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:56.814592+00:00
-- url     : https://prove2.me/theorems/1b537f1a-0f10-5d67-b2e8-8ed3e26be50d
-- title:
--   B2: Jp card le
-- statement:
--   The B2 construction uses the Jp card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L35-L36

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.Jp_card_le (J : Finset (Fin (r + K))) : (Jp J).card ≤ r := by sorry
