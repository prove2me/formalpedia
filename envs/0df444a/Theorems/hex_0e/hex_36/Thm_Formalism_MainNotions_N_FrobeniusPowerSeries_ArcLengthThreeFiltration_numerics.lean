-- Prove2me | Theorems.hex_0e.hex_36.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_numerics
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.numerics
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:34:17.878818+00:00
-- url     : https://prove2.me/theorems/0e36350f-bf66-439a-8274-3ed82c9376ae
-- title:
--   Arc Length Three Filtration: numerics
-- statement:
--   The Arc Length Three Filtration construction uses the numerics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Numerics.lean#L8-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Numerics.lean#L8-L59

import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_9f.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Numerics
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
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.numerics (l b w S η b₁ w' σ A : ℕ) (hl : 11 ≤ l) (hη20 : 20 * η ≤ b) (hS20 : 20 * S ≤ b)
    (hw20 : 20 * w ≤ b) (hb₁ : b ≤ b₁) (hw' : w' ≤ w) (hηw' : η < w')
    (hy : l * (w' + S + η) ≤ b₁)
    (hσ : (σ : ℝ) ≤ 3 * Sg l (b + η + S) w S η)
    (hA : (A : ℝ) ≤ (((b + η + S : ℕ) : ℝ) + η) / ((l : ℝ) - 1) + 1)
    (hsm : 40 * Sg l (b + η + S) w S η ≤ (b : ℝ) / 4) :
    ∃ s₁ : ℕ, 2 * σ < s₁ ∧ A + s₁ - 1 < b₁ - η ∧
      ¬ (((s₁ : ℝ) - 2 * σ) ≤ max 0 (((w' + S + η : ℕ) : ℝ) - ((b₁ - η - (A + s₁ - 1) : ℕ) : ℝ) / l + 2 +
        Real.logb l ((w' + S + η : ℕ) : ℝ))) ∧
      (s₁ : ℝ) ≤ 10 * Sg l (b + η + S) w S η := by sorry
