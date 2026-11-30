-- Prove2me | Theorems.hex_1e.hex_14.Thm_DualFramesAlt_Val_valuation_eq_of_emult
-- name    : DualFramesAlt.Val.valuation_eq_of_emult
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:18.519278+00:00
-- url     : https://prove2.me/theorems/1e1412f1-c660-5572-8527-e6dd69d9f1b1
-- title:
--   Val: valuation eq of emult
-- statement:
--   The Val construction uses the valuation eq of emult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L23-L29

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

theorem DualFramesAlt.Val.valuation_eq_of_emult {x : ℤ_[p]} {n : ℕ} (h : emultiplicity (p : ℤ_[p]) x = n) :
    x.valuation = n := by sorry
