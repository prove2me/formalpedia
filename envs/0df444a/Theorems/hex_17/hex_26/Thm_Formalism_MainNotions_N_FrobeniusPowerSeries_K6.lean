-- Prove2me | Theorems.hex_17.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_K6
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.K6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:33:18.728423+00:00
-- url     : https://prove2.me/theorems/1726a05e-20a6-5311-8d93-8e33f7161a2b
-- title:
--   Frobenius Power Series: K6
-- statement:
--   The Frobenius Power Series construction uses the K6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L359-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L359-L384

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.K6 (l : ℕ) (hl : 11 ≤ l) (b w S η H : ℕ) (hηb : 20 * η ≤ b) (hSb : 20 * S ≤ b)
    (hwb : 20 * w ≤ b) (hH : H ≤ b + 2 * η + S)
    (hsm : 40 * Sg l (b + η + S) w S η ≤ (b : ℝ) / 4) (a : ℕ)
    (ha : (a : ℝ) ≤ (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + cW l H + 1) :
    2 * a + η + 1 ≤ b := by sorry
