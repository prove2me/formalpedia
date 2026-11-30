-- Prove2me | Theorems.hex_00.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQeps
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.kQeps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:13:05.188996+00:00
-- url     : https://prove2.me/theorems/00103132-5d9a-5a91-bb27-06bea59e0c19
-- title:
--   Std: k Qeps
-- statement:
--   The Std construction uses the k Qeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L142-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L142-L155

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.kQeps (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) : X.k * X.Q ≤ eps X C0 * X.b' := by sorry
