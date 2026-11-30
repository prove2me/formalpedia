-- Prove2me | Theorems.hex_0c.hex_e1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_max_sub_le_errorScale
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.max_sub_le_errorScale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:34.799095+00:00
-- url     : https://prove2.me/theorems/0ce1b603-e0d0-49fc-9ce4-1fac3abea1c8
-- title:
--   Frobenius Power Series: max sub le error Scale
-- statement:
--   The Frobenius Power Series construction uses the max sub le error Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L324-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L324-L336

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.max_sub_le_errorScale (l : ℕ) (hl : 11 ≤ l) (b wm w S η : ℕ) (hb : 1 ≤ b) (B s si' : ℝ)
    (hsi : max 0 ((w : ℝ) - B / l - η / (l : ℝ) ^ 2 - 1) ≤ si')
    (hs : s ≤ max 1 ((w : ℝ) - B / l + 16 / 5 * Sg l (b + η + S) wm S η)) :
    max 0 (s - si') ≤ 43 / 10 * Sg l (b + η + S) wm S η := by sorry
