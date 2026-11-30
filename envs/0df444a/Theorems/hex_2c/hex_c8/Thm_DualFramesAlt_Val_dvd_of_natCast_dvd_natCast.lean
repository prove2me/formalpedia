-- Prove2me | Theorems.hex_2c.hex_c8.Thm_DualFramesAlt_Val_dvd_of_natCast_dvd_natCast
-- name    : DualFramesAlt.Val.dvd_of_natCast_dvd_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:01.398346+00:00
-- url     : https://prove2.me/theorems/2cc8ef7f-285c-40c4-ae0f-593ae55e8953
-- title:
--   Val: dvd of nat Cast dvd nat Cast
-- statement:
--   The Val construction uses the dvd of nat Cast dvd nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L47-L50

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]

theorem DualFramesAlt.Val.dvd_of_natCast_dvd_natCast {m : ℕ} (h : (p : ℤ_[p]) ∣ (m : ℤ_[p])) : p ∣ m := by sorry
