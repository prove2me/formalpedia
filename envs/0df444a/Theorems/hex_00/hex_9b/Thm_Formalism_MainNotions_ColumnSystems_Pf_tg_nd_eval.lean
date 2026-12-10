-- Prove2me | Theorems.hex_00.hex_9b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_nd_eval
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tg_nd_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:31:58.057548+00:00
-- url     : https://prove2.me/theorems/009be625-68d8-534e-8c6c-4158c40004a0
-- title:
--   Pf: tg nd eval
-- statement:
--   The Pf construction uses the tg nd eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L203-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L203-L210

import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.tg_nd_eval {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
    (j : Fin (numSeg X.TT)) (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X) :
    tgHD L j ju du (tgWN X) + tgWM X j A (tgWN X) =
      nuSeg C0 CE1 CE2 X j ju (L.jp j) du A + A ((topEnd X j, false), 0) := by sorry
