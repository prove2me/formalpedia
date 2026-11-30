-- Prove2me | Theorems.hex_42.hex_6b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_mul
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:16.415189+00:00
-- url     : https://prove2.me/theorems/426b12aa-44e7-5369-9efb-3b3cc825eba2
-- title:
--   Gd: mul
-- statement:
--   The Gd construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L23-L33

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

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.mul (hF : Antitone F) (H : Gd F h A v) (u : PowerSeries LL) :
    Gd F h (fun j => u * A j) v := by sorry
