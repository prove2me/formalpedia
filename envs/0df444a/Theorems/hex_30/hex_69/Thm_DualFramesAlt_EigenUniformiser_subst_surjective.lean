-- Prove2me | Theorems.hex_30.hex_69.Thm_DualFramesAlt_EigenUniformiser_subst_surjective
-- name    : DualFramesAlt.EigenUniformiser.subst_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:40.271975+00:00
-- url     : https://prove2.me/theorems/306944bc-806f-4cc3-a922-f4eaebb60fdf
-- title:
--   Eigen Uniformiser: subst surjective
-- statement:
--   The Eigen Uniformiser construction uses the subst surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L88-L89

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
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1

theorem DualFramesAlt.EigenUniformiser.subst_surjective (f : PowerSeries O) : ∃ g : PowerSeries O, f = PowerSeries.subst p g := by sorry
