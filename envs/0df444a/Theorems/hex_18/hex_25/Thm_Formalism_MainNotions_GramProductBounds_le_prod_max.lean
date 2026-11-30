-- Prove2me | Theorems.hex_18.hex_25.Thm_Formalism_MainNotions_GramProductBounds_le_prod_max
-- name    : Formalism.MainNotions.GramProductBounds.le_prod_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:22.668577+00:00
-- url     : https://prove2.me/theorems/1825c2e8-287a-5338-8134-e2eed073cf56
-- title:
--   Gram Product Bounds: le prod max
-- statement:
--   The Gram Product Bounds construction uses the le prod max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L17-L20

import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Definitions.hex_37.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.GramProductBounds.le_prod_max {ι : Type} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → ℝ) :
    max 1 (f a) ≤ ∏ l ∈ s, max 1 (f l) := by sorry
