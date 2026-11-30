-- Prove2me | Theorems.hex_22.hex_f7.Thm_DualFramesAlt_EigenUniformiser_dvd_of_coeff_subst_X_pow_ne_zero
-- name    : DualFramesAlt.EigenUniformiser.dvd_of_coeff_subst_X_pow_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:06.070496+00:00
-- url     : https://prove2.me/theorems/22f71a41-9603-4e51-81db-99c11525dc60
-- title:
--   Eigen Uniformiser: dvd of coeff subst X pow ne zero
-- statement:
--   The Eigen Uniformiser construction uses the dvd of coeff subst X pow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L152-L156

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]

theorem DualFramesAlt.EigenUniformiser.dvd_of_coeff_subst_X_pow_ne_zero {s : ℕ} (hs : s ≠ 0) (h : PowerSeries O) (k : ℕ)
    (hk : coeff k (PowerSeries.subst (X ^ s : PowerSeries O) h) ≠ 0) : s ∣ k := by sorry
