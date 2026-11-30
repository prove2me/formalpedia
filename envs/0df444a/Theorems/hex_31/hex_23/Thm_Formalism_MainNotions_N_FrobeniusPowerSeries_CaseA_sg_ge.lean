-- Prove2me | Theorems.hex_31.hex_23.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_CaseA_sg_ge
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.sg_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:53:50.9797+00:00
-- url     : https://prove2.me/theorems/31230bde-55c5-4b53-bb30-ae496d000e32
-- title:
--   Case A: sg ge
-- statement:
--   The Case A construction uses the sg ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbNn.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbNn.lean#L21-L31

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.sg_ge (l h w S η : ℕ) (hl : 11 ≤ l) (h1 : 1 ≤ h) :
    0 ≤ (h:ℝ) * ((l:ℝ)⁻¹) ^ 2 ∧ 0 ≤ (w:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ (S:ℝ) * (l:ℝ)⁻¹ ∧
      0 ≤ (η:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ Real.logb l (2 * (h:ℝ)) ∧
      Real.logb l (2 * (h:ℝ)) + 1 + (η:ℝ) * (l:ℝ)⁻¹ ≤ Sg l h w S η ∧ 1 ≤ Sg l h w S η := by sorry
