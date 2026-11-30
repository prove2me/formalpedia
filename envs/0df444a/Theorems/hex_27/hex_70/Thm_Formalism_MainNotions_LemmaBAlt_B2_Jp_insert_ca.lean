-- Prove2me | Theorems.hex_27.hex_70.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_insert_ca
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Jp_insert_ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:13.54373+00:00
-- url     : https://prove2.me/theorems/2770c9a4-19c9-5f0a-a927-c858d0e56ce7
-- title:
--   B2: Jp insert ca
-- statement:
--   The B2 construction uses the Jp insert ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L50-L51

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

theorem Formalism.MainNotions.LemmaBAlt.B2.Jp_insert_ca (J : Finset (Fin (r + K))) (a : Fin r) : Jp (insert (Fin.castAdd K a) J) = insert a (Jp J) := by sorry
