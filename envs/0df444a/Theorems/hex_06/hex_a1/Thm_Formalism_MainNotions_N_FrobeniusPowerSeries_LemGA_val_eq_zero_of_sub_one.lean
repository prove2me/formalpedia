-- Prove2me | Theorems.hex_06.hex_a1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_val_eq_zero_of_sub_one
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.val_eq_zero_of_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:54.86222+00:00
-- url     : https://prove2.me/theorems/06a1bfca-7dcc-4c5a-8682-f8dcbf33f660
-- title:
--   Lem GA: val eq zero of sub one
-- statement:
--   The Lem GA construction uses the val eq zero of sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L47-L49

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.val_eq_zero_of_sub_one {y : LL} (h : 0 < v (y - 1)) : v y = 0 := by sorry
