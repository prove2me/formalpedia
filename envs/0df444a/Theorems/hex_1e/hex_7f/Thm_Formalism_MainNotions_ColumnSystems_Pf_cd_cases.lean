-- Prove2me | Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cd_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:23:29.749311+00:00
-- url     : https://prove2.me/theorems/1e7fa773-ba28-46de-a23f-d357aa05a4be
-- title:
--   Pf: cd cases
-- statement:
--   The Pf construction uses the cd cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L11-L22

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.cd_cases (x y : Fin n') :
    (x.val ≤ y.val ∧ cdist x y = y.val - x.val) ∨ (y.val < x.val ∧ cdist x y = y.val + n' - x.val) := by sorry
