-- Prove2me | Theorems.hex_04.hex_b5.Thm_Formalism_MainNotions_N_Ln34_RankInverseBounds_inv_mono
-- name    : Formalism.MainNotions.N.Ln34.RankInverseBounds.inv_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:31.81295+00:00
-- url     : https://prove2.me/theorems/04b5eaf7-640a-43f8-b9bd-f4657ae20944
-- title:
--   Rank Inverse Bounds: inv mono
-- statement:
--   The Rank Inverse Bounds construction uses the inv mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L27-L31

import Mathlib
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankInverseBounds
open Module
open scoped Classical
variable {O V : Type*} [CommRing O] [IsDomain O] [AddCommGroup V] [Module O V]

theorem Formalism.MainNotions.N.Ln34.RankInverseBounds.inv_mono (γ : V →ₗ[O] V) (K' : Submodule O V) {P P' : Submodule O V} (h : P' ≤ P) :
    Inv γ K' P' ≤ Inv γ K' P := by sorry
