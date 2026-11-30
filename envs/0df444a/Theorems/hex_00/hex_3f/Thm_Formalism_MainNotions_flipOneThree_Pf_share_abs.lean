-- Prove2me | Theorems.hex_00.hex_3f.Thm_Formalism_MainNotions_flipOneThree_Pf_share_abs
-- name    : Formalism.MainNotions.flipOneThree.Pf.share_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:03:17.003242+00:00
-- url     : https://prove2.me/theorems/003f25f0-6df7-56ef-b1a4-824ecfeac5db
-- title:
--   Pf: share abs
-- statement:
--   The Pf construction uses the share abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L172-L179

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

theorem Formalism.MainNotions.flipOneThree.Pf.share_abs (L H Hp Cl κ₁ κ₂ ep : ℝ) (hL : 0 ≤ L) (_hH : 0 ≤ H) (hCl : 0 ≤ Cl) (h1 : 0 ≤ κ₁) (h1' : κ₁ ≤ 1)
    (h2 : 0 ≤ κ₂) (hep : 0 ≤ ep) (a1 : Cl * H ≤ L) (a2 : (1 - ep) * L ≤ Cl * H) (a3 : Hp ≤ 2 * H) :
    (1 - (κ₁ + 2 * κ₂ + ep)) * L ≤ Cl * ((1 - κ₁) * H - κ₂ * Hp) := by sorry
