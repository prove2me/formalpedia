-- Prove2me | Theorems.hex_36.hex_db.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Fv_anti
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.Fv_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:26.393072+00:00
-- url     : https://prove2.me/theorems/36db4162-d138-54db-a789-5ea02ca6bc8c
-- title:
--   Level Expansions: Fv anti
-- statement:
--   The Level Expansions construction uses the Fv anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L117-L120

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.Fv_anti : Antitone (Fv LL V) := by sorry
