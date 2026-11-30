-- Prove2me | Theorems.hex_12.hex_96.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_v_pow_coe
-- name    : Formalism.L2.FormalSeriesBounds.ValuationNonnegativity.v_pow_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:46:12.129724+00:00
-- url     : https://prove2.me/theorems/1296b6a1-aba0-4fbc-b5e3-d4ae179c9dfb
-- title:
--   Valuation Nonnegativity: v pow coe
-- statement:
--   The Valuation Nonnegativity construction uses the v pow coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndependenceBoundRaw.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndependenceBoundRaw.lean#L48-L50

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9f.hex_ba.Def_Formalism_LocalToGlobal_CharacterGerms_IndependenceBoundRaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ValuationNonnegativity
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.ValuationNonnegativity.v_pow_coe {a : C} {t : ℝ} (h : V.v a = (t : WithTop ℝ)) (k : ℕ) :
    V.v (a ^ k) = (((k : ℝ) * t : ℝ) : WithTop ℝ) := by sorry
