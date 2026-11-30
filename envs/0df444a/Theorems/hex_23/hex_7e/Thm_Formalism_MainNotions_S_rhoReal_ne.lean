-- Prove2me | Theorems.hex_23.hex_7e.Thm_Formalism_MainNotions_S_rhoReal_ne
-- name    : Formalism.MainNotions.S.rhoReal_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:52.353215+00:00
-- url     : https://prove2.me/theorems/237efbbe-61b0-58b5-acfa-7e286dbfebea
-- title:
--   S: rho Real ne
-- statement:
--   The S construction uses the rho Real ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalDataRealPlace.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalDataRealPlace.lean#L53-L53

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions MeasureTheory
open scoped InnerProductSpace ComplexOrder nonZeroDivisors NumberField
variable (D : D7)

theorem Formalism.MainNotions.S.rhoReal_ne (i s : ℕ) : rhoReal D i s ≠ 0 := by sorry
