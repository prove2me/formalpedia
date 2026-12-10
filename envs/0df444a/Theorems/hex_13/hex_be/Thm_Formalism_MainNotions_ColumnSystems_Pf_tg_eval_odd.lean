-- Prove2me | Theorems.hex_13.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_eval_odd
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tg_eval_odd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:34:04.107489+00:00
-- url     : https://prove2.me/theorems/13be663c-b501-5d2f-8f51-3094ede090b5
-- title:
--   Pf: tg eval odd
-- statement:
--   The Pf construction uses the tg eval odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L18-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCGlue.lean#L18-L56

import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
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
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.tg_eval_odd (L : LvDat C0 CE1 CE2 mu X β) (ju : ∀ j, Fin (X.seg C0 CE1 CE2 j).t → ℕ)
    (du : ∀ j, Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X) (j : Fin (numSeg X.TT)) (i0 : Fin (segS X.TT j)) (b0 : Bool) :
    ∑ j', (tgHD L j' (ju j') (du j') (wLet X (topOdd X j i0, b0)) + tgWM X j' A (wLet X (topOdd X j i0, b0))) =
      (X.seg C0 CE1 CE2 j).P X.p i0 * (jE (X.seg C0 CE1 CE2 j) (ju j) i0.val + du j (if b0 then chW i0 else chE i0)) +
        ∑ c, A ((topOdd X j i0, b0), c) := by sorry
