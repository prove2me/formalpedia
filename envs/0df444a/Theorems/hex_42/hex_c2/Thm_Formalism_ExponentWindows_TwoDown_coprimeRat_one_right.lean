-- Prove2me | Theorems.hex_42.hex_c2.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_one_right
-- name    : Formalism.ExponentWindows.TwoDown.coprimeRat_one_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:34:01.926165+00:00
-- url     : https://prove2.me/theorems/42c20756-dd46-5b5d-b4b0-945c35c0a784
-- title:
--   Two Down: coprime Rat one right
-- statement:
--   The Two Down construction uses the coprime Rat one right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L265-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L265-L266

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)

theorem Formalism.ExponentWindows.TwoDown.coprimeRat_one_right (f : PowerSeries O) : CoprimeRat ϖ f 1 := by sorry
