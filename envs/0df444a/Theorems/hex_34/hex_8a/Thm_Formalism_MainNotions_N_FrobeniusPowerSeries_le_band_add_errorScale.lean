-- Prove2me | Theorems.hex_34.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_le_band_add_errorScale
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.le_band_add_errorScale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:34:52.933785+00:00
-- url     : https://prove2.me/theorems/348a06f4-20db-46d4-b8f2-5a938400a862
-- title:
--   Frobenius Power Series: le band add error Scale
-- statement:
--   The Frobenius Power Series construction uses the le band add error Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L269-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L269-L322

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.le_band_add_errorScale (l : ℕ) (hl : 11 ≤ l) (b wm w S η b₁ : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hw : w ≤ wm) (hb₁ : b ≤ b₁) (hb₁' : b₁ ≤ b + η) (A σ s Cb : ℝ) (hCb : 2 ≤ Cb)
    (hA : A ≤ ((b₁ : ℝ) + S + η) / l + 5 / 2 * Sg l (b + η + S) wm S η) (hσ : σ ≤ 3 * Sg l (b + η + S) wm S η)
    (hth : (w : ℝ) < A + η + 2 * σ + 2)
    (hs : s ≤ max 1 ((w : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg l (b + η + S) wm S η)) :
    s ≤ η * (if |(l : ℝ) * w - b| ≤
        Cb * ((l : ℝ) * η + (l : ℝ) * S + (b : ℝ) / l + w + (l : ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)))
        then 1 else 0) + 28 * Sg l (b + η + S) wm S η := by sorry
