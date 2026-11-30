-- Prove2me | Theorems.hex_1c.hex_a0.Thm_DualFramesAlt_EigenUniformiser_piPrime_invariant
-- name    : DualFramesAlt.EigenUniformiser.piPrime_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:19.321354+00:00
-- url     : https://prove2.me/theorems/1ca01ff2-ac48-4cad-8237-c003e0aa4492
-- title:
--   Eigen Uniformiser: pi Prime invariant
-- statement:
--   The Eigen Uniformiser construction uses the pi Prime invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L42-L46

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
variable (D : Data O Δ)

theorem DualFramesAlt.EigenUniformiser.piPrime_invariant (δ : Δ) : D.ρ δ (piPrime D) = piPrime D := by sorry
