-- Prove2me | Theorems.hex_16.hex_a4.Thm_Formalism_MainNotions_N_LocalShareBounds_le_five
-- name    : Formalism.MainNotions.N.LocalShareBounds.le_five
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:23.685614+00:00
-- url     : https://prove2.me/theorems/16a48741-e65c-5a31-a3f8-1bb4f29ba06e
-- title:
--   Local Share Bounds: le five
-- statement:
--   The Local Share Bounds construction uses the le five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L148-L150

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.N.LocalShareBounds.le_five {x a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : x ≤ a ∨ x ≤ b ∨ x ≤ c ∨ x ≤ d ∨ x ≤ e) : x ≤ a + b + c + d + e := by sorry
