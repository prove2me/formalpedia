-- Prove2me | Theorems.hex_12.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairS_at
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pairS_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:59:42.562678+00:00
-- url     : https://prove2.me/theorems/12a61f4f-40bd-5806-8aec-f898cd8cd773
-- title:
--   Pf: pair S at
-- statement:
--   The Pf construction uses the pair S at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptBlocksHolds.lean#L11-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptBlocksHolds.lean#L11-L220

import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_7b.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
set_option maxHeartbeats 4000000

theorem Formalism.MainNotions.ColumnSystems.Pf.pairS_at {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    PairSAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
