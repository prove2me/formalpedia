-- Prove2me | Theorems.hex_13.hex_b2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zpow_val_zero
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.zpow_val_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:20:55.572076+00:00
-- url     : https://prove2.me/theorems/13b2f19f-3823-4594-be0b-2e07491bf078
-- title:
--   Lem GA: zpow val zero
-- statement:
--   The Lem GA construction uses the zpow val zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L166-L173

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.zpow_val_zero {x : LL} (hx : v x = 0) (hne : x ≠ 0) (z : ℤ) : v (x ^ z) = 0 := by sorry
