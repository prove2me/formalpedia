-- Prove2me | Theorems.hex_06.hex_12.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jt_insert_na
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Jt_insert_na
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:49.284295+00:00
-- url     : https://prove2.me/theorems/0612c967-78b3-5667-a971-2c340fa55a78
-- title:
--   B2: Jt insert na
-- statement:
--   The B2 construction uses the Jt insert na property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L59-L60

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

theorem Formalism.MainNotions.LemmaBAlt.B2.Jt_insert_na (J : Finset (Fin (r + K))) (b : Fin K) : Jt (insert (Fin.natAdd r b) J) = insert b (Jt J) := by sorry
