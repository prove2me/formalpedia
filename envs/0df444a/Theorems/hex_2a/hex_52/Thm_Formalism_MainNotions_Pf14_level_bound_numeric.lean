-- Prove2me | Theorems.hex_2a.hex_52.Thm_Formalism_MainNotions_Pf14_level_bound_numeric
-- name    : Formalism.MainNotions.Pf14.level_bound_numeric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:23.722922+00:00
-- url     : https://prove2.me/theorems/2a523119-b3f8-5c75-90d2-a6ae8a8ff8a8
-- title:
--   Pf14: level bound numeric
-- statement:
--   The Pf14 construction uses the level bound numeric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/NumericProductInequality.lean#L50-L62

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.level_bound_numeric (C Ct0 r N X c0 z : ℝ) (hC2 : 2 ≤ C) (hC3 : Ct0 ≤ C) (hr : 2 ≤ r) (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hc0 : 0 ≤ c0) : Ct0 * N * X + N * c0 + (r * N * c0 + z) ≤ C * r * N * (X + c0) + z := by sorry
