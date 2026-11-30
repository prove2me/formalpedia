-- Prove2me | Theorems.hex_22.hex_1f.Thm_DualFramesAlt_EigenUniformiser_rho_subst
-- name    : DualFramesAlt.EigenUniformiser.rho_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:52.23047+00:00
-- url     : https://prove2.me/theorems/221fd062-8422-45f5-98a6-4f4db23c6c90
-- title:
--   Eigen Uniformiser: rho subst
-- statement:
--   The Eigen Uniformiser construction uses the rho subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L33-L35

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

theorem DualFramesAlt.EigenUniformiser.rho_subst (δ : Δ) {p : PowerSeries O} (hp : constantCoeff p = 0) (g : PowerSeries O) :
    D.ρ δ (PowerSeries.subst p g) = PowerSeries.subst (D.ρ δ p) g := by sorry
