-- Prove2me | Theorems.hex_20.hex_1e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_van_of_dvd
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.van_of_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:21.589628+00:00
-- url     : https://prove2.me/theorems/201eee9f-fbeb-5ffd-bafe-b5792133e19c
-- title:
--   Level Expansions: van of dvd
-- statement:
--   The Level Expansions construction uses the van of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L229-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L229-L236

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

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.van_of_dvd {y u G : PowerSeries LL} (hy : y = X * u) (N : ℕ) :
    ∀ i < N, coeff i (y ^ N * G) = 0 := by sorry
