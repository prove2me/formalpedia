-- Prove2me | Theorems.hex_3c.hex_f0.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_tops
-- name    : Formalism.MainNotions.flipOneThree.Pf.dimV_tops
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:54.193014+00:00
-- url     : https://prove2.me/theorems/3cf0aaa1-bab6-5650-99c5-059a5613ae17
-- title:
--   Pf: dim V tops
-- statement:
--   The Pf construction uses the dim V tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L128-L137

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.dimV_tops (hW : WeylV) {p n' : ℕ} (R : RS p n') (mm : ℕ) (TT : Finset (Fin n'))
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (hdom : IsDominant lam0) (hz : ∀ s, s ∉ TT → lam0 s = 0) :
    ((dimV R.Kf lam0 : ℕ) : ℚ) = ∏ s : TT, weylDim (mm + 2) (lamAt lam0 s.val) := by sorry
