-- Prove2me | Theorems.hex_01.hex_50.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_exists_exp
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.exists_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:09.153359+00:00
-- url     : https://prove2.me/theorems/0150349c-f016-5ba5-9be9-8bd45901c02d
-- title:
--   Place Label Teichmuller: exists exp
-- statement:
--   The Place Label Teichmuller construction uses the exists exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L685-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L685-L709

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.exists_exp (τ : ℂ ≃+* ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, a.Coprime n ∧ ∀ z : ℂ, z ^ n = 1 → τ z = z ^ a := by sorry
