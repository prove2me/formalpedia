-- Prove2me | Theorems.hex_33.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_Gt_support_finite
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Gt_support_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:33:41.99179+00:00
-- url     : https://prove2.me/theorems/334673c7-5217-43f3-8908-4f62286f78a1
-- title:
--   Pf: Gt support finite
-- statement:
--   The Pf construction uses the Gt support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L143-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L143-L158

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.Gt_support_finite (hCD : ChainDimAt) {s r : ℕ} (LLk : ChainLetters (2 * s + 1)) (B : ℕ) :
    (support (Gt (r := r) LLk B)).Finite := by sorry
