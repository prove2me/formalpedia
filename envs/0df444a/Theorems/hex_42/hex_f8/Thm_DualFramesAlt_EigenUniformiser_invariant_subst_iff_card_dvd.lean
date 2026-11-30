-- Prove2me | Theorems.hex_42.hex_f8.Thm_DualFramesAlt_EigenUniformiser_invariant_subst_iff_card_dvd
-- name    : DualFramesAlt.EigenUniformiser.invariant_subst_iff_card_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:18.832885+00:00
-- url     : https://prove2.me/theorems/42f8a467-2f9a-4f58-a660-a5caf48fa06b
-- title:
--   Eigen Uniformiser: invariant subst iff card dvd
-- statement:
--   The Eigen Uniformiser construction uses the invariant subst iff card dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L104-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L104-L135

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
variable (hs : IsUnit (Fintype.card Δ : O))

theorem DualFramesAlt.EigenUniformiser.invariant_subst_iff_card_dvd (g : PowerSeries O) :
    (∀ δ, D.ρ δ (PowerSeries.subst (pi1 D hs) g) = PowerSeries.subst (pi1 D hs) g) ↔
      ∀ k, coeff k g ≠ 0 → Fintype.card Δ ∣ k := by sorry
