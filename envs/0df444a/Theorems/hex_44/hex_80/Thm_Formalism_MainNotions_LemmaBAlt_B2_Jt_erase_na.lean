-- Prove2me | Theorems.hex_44.hex_80.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jt_erase_na
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Jt_erase_na
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:50:41.52869+00:00
-- url     : https://prove2.me/theorems/44808ce8-6710-58e4-b344-ba869a0d6c8f
-- title:
--   B2: Jt erase na
-- statement:
--   The B2 construction uses the Jt erase na property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L47-L48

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

theorem Formalism.MainNotions.LemmaBAlt.B2.Jt_erase_na (J : Finset (Fin (r + K))) (b : Fin K) : Jt (J.erase (Fin.natAdd r b)) = (Jt J).erase b := by sorry
