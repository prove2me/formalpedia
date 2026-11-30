-- Prove2me | Theorems.hex_00.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Hb1
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.Hb1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:17:07.683019+00:00
-- url     : https://prove2.me/theorems/00c4b40f-17fe-54ad-8a51-8230a254f1d1
-- title:
--   Std: Hb1
-- statement:
--   The Std construction uses the Hb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdLowerBounds.lean#L379-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdLowerBounds.lean#L379-L390

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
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
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.Hb1 (S : Std C0 Cde CE1 CE2 H X) (hH : 0 ≤ H) : H * (X.k ^ 3 * X.Q * X.Y) ≤ X.b' := by sorry
