-- Prove2me | Theorems.hex_30.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_half_ratio_le_segment_base_of_std
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.half_ratio_le_segment_base_of_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:59:34.828059+00:00
-- url     : https://prove2.me/theorems/3056e60d-6609-423d-8891-9e367b6a0cfb
-- title:
--   Std: half ratio le segment base of std
-- statement:
--   The Std construction uses the half ratio le segment base of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/LeAndHalfLeProdOneSubExpNegOfBounds.lean#L88-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/LeAndHalfLeProdOneSubExpNegOfBounds.lean#L88-L129

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.half_ratio_le_segment_base_of_std (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT)) :
    (X.a : ℝ) / (2 * X.Q) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by sorry
