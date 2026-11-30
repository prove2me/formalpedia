-- Prove2me | Theorems.hex_05.hex_5c.Thm_DualFramesAlt_EigenUniformiser_piPrime_eq
-- name    : DualFramesAlt.EigenUniformiser.piPrime_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:27.344804+00:00
-- url     : https://prove2.me/theorems/055ceb42-3057-4055-a282-e3ac7c3e14b3
-- title:
--   Eigen Uniformiser: pi Prime eq
-- statement:
--   The Eigen Uniformiser construction uses the pi Prime eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L139-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L139-L151

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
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
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]

theorem DualFramesAlt.EigenUniformiser.piPrime_eq (D : Data O Δ) :
    ∃ v' : PowerSeries O, IsUnit v' ∧ piPrime D = X ^ Fintype.card Δ * v' ∧
      constantCoeff v' = ∏ δ, (D.ω δ : O) := by sorry
