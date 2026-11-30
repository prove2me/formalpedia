-- Prove2me | Theorems.hex_17.hex_fd.Thm_LevelStatements_Ln03_not_dvd_natCast
-- name    : LevelStatements.Ln03.not_dvd_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:42.141735+00:00
-- url     : https://prove2.me/theorems/17fd7352-37c5-45e3-8fd5-9c2689ac7b4a
-- title:
--   Ln03: not dvd nat Cast
-- statement:
--   The Ln03 construction uses the not dvd nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L23-L29

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem LevelStatements.Ln03.not_dvd_natCast (b : ℕ) (hb : ¬ l ∣ b) : ¬ (l : ℤ_[l]) ∣ (b : ℤ_[l]) := by sorry
